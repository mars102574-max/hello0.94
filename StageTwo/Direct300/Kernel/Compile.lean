import Direct300.Kernel.Emit
import Direct300.Kernel.Choose

namespace Direct300.Kernel
open Lean Elab Command
set_option autoImplicit false

private def spanName (i j : Nat) : Name :=
  Name.mkSimple ("page_" ++ toString i ++ "_" ++ toString j)

structure Repairs where
  pages : List (Nat × Ident) := []
  left : Option (Nat × Ident) := none
  right : Option (Nat × Ident) := none

def addRepair (s : Slice) (patch : Repairs) (kind : Name) (idx : Nat) (src : Ident) :
    CommandElabM Repairs := do
  if kind == `page then
    unless idx < s.pages do throwErrorAt src "page {idx} is outside this slice"
    if patch.pages.any (fun p => p.1 == idx) then throwErrorAt src "duplicate page {idx}"
    return { patch with pages := (idx,src) :: patch.pages }
  if kind == `left then
    unless 528 < idx && idx < s.lower do throwErrorAt src "invalid left buffer start"
    if patch.left.isSome then throwErrorAt src "duplicate left buffer"
    return { patch with left := some (idx,src) }
  if kind == `right then
    unless s.upper < idx && idx ≤ 40000000000 do throwErrorAt src "invalid right buffer end"
    if patch.right.isSome then throwErrorAt src "duplicate right buffer"
    return { patch with right := some (idx,src) }
  throwErrorAt src "expected page, left or right"

private def checkPack (a b : Nat) (src : Ident) : CommandElabM Unit :=
  liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo src
    let ty ← Meta.inferType (mkConst name)
    let expected := mkApp2 (mkConst ``Pack) (mkNatLit a) (mkNatLit b)
    unless ← Meta.isDefEq ty expected do
      throwErrorAt src "expected Pack {a} {b}, got {ty}"

private def emitRange (s : Slice) (patch : Repairs) :
    Nat → Nat → Nat → Name → CommandElabM Unit
  | 0, _, _, _ => throwError "invalid page tree"
  | k+1, i, j, name => do
    if i+1 == j then
      let lo := cut s i
      let hi := cut s j
      if let some (_,src) := patch.pages.find? (fun v => v.1 == i) then
        return ← emitReplacement name lo hi src
      let some ps := scan lo hi
        | throwError "undecided Q80 sign or bracket on page {i} ({lo}, {hi}]"
      unless Psi094.Shard.inside (lo*unit) (hi*unit) (data ps) do
        throwError "overlapping or out-of-range brackets on page {i} ({lo}, {hi}]"
      emitPack name lo hi ps
    else
      let m := (i+j)/2
      let l := spanName i m
      let r := spanName m j
      emitRange s patch k i m l
      emitRange s patch k m j r
      emitJoin name l r

def finishSlice : CommandElabM Unit := do
  let bodyId := mkIdent `body
  let leftId := mkIdent `leftGuard
  let rightId := mkIdent `rightGuard
  let planId := mkIdent `plan
  let spec := mkIdent `slice
  let boundsId := mkIdent `bounds
  let receipt := mkIdent `certificate
  let rowsId := mkIdent `rows
  let closed := mkIdent `complete
  elabCommand (← `(def $rowsId : Psi094.Shard.Data := Direct300.Kernel.Pack.rows $bodyId))
  elabCommand (← `(theorem $receipt : Direct300.Certified $planId $rowsId :=
    Direct300.Kernel.certify (s:=$spec) (ok:=(And.left $boundsId)) $bodyId $leftId $rightId
      (by decide +kernel) (by decide +kernel) (by decide +kernel)))
  elabCommand (← `(theorem $closed : Direct300.Fine.Sealed
      (Direct300.Slice.lower $spec) (Direct300.Slice.upper $spec)
      (Direct300.Slice.expected $spec) $rowsId :=
    Direct300.Certified.complete $receipt))

def emitSlice (s : Slice) (patch : Repairs := {}) : CommandElabM Unit := do
  unless s.lower < s.upper && s.prefixLo + s.expected == s.prefixHi && s.expected > 0 do
    throwError "inconsistent slice bounds"
  for (i,src) in patch.pages do checkPack (cut s i) (cut s (i+1)) src
  if let some (lo,src) := patch.left then checkPack lo s.lower src
  if let some (hi,src) := patch.right then checkPack s.upper hi src
  if let some (lo, src) := patch.left then
    emitReplacement `leftGuard lo s.lower src
  else
    let some l := buffer true s.lower s.prefixLo
      | throwError "no certified lower Turing bound at {s.lower}"
    emitPack `leftGuard l.lo l.hi l.points
  if let some (hi, src) := patch.right then
    emitReplacement `rightGuard s.upper hi src
  else
    let some r := buffer false s.upper s.prefixHi
      | throwError "no certified upper Turing bound at {s.upper}"
    emitPack `rightGuard r.lo r.hi r.points
  emitRange s patch (s.pages.log2+2) 0 s.pages `body
  finishSlice

elab "direct300_slice " a:num b:num l:num r:num : command => do
  emitSlice ⟨a.getNat,b.getNat,l.getNat,r.getNat,r.getNat-l.getNat⟩

syntax "direct300_repair " num num num num " [" (ident num " => " ident),+ "]" : command

elab_rules : command
  | `(direct300_repair $a:num $b:num $l:num $r:num [$[$kind:ident $idx:num => $src:ident],*]) => do
    let s : Slice := ⟨a.getNat,b.getNat,l.getNat,r.getNat,r.getNat-l.getNat⟩
    let mut p : Repairs := {}
    for tag in kind, n in idx, id in src do
      p ← addRepair s p tag.getId n.getNat id
    emitSlice s p

elab "direct300_finish" : command => finishSlice

end Direct300.Kernel
