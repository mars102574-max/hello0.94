import Direct300.Kernel.Emit
import Direct300.Kernel.Choose
import Direct300.Kernel.Packed

namespace Direct300.Kernel
open Lean Elab Command
set_option autoImplicit false

register_option direct300.packPages : Bool := {
  defValue := false
  descr := "Check all brackets of each body page in one kernel decision. This can raise peak memory."
}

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

private def fields (p : Bracket) :=
  (p.row,p.left.neg,p.right.neg,p.left.euler,p.right.euler)

def segmentTerm (a b : Nat) (ps : List Bracket) : CommandElabM (TSyntax `term) := do
  unless a ≤ b && Psi094.Shard.inside (a*unit) (b*unit) (data ps) do
    throwError "overlapping or out-of-range brackets in ({a}, {b}]"
  if !direct300.packPages.get (← getOptions) then
    let term ← packTerm a b ps
    return ← `(Direct300.Kernel.Segment.leaf $term)
  let z := Packed.encode a b ps
  unless (Packed.decode a b ps.length z).map fields == ps.map fields do
    throwError "invalid Q80 width, signs or encoding in ({a}, {b}]"
  let lo := natLit a
  let hi := natLit b
  let n := natLit ps.length
  let code := natLit z
  `(Direct300.Kernel.Segment.leaf
    (Direct300.Kernel.Packed.checked $lo $hi $n $code (by decide +kernel)))

private def segmentAt (s : Slice) (patch : Repairs) (i : Nat) : CommandElabM (TSyntax `term) := do
  let a := cut s i
  let b := cut s (i+1)
  if let some (_,src) := patch.pages.find? (fun v => v.1 == i) then
    let lo := natLit a
    let hi := natLit b
    return ← `(Direct300.Kernel.Segment.leaf
      (Direct300.Kernel.reuse $lo $hi $src (by decide +kernel)))
  let some ps := scan a b
    | throwError "undecided Q80 sign or bracket on page {i} ({a}, {b}]"
  segmentTerm a b ps

private def namedSpan : Nat := 64

private def emitRange (leaf : Nat → CommandElabM (TSyntax `term)) :
    Nat → Nat → Nat → CommandElabM (TSyntax `term)
  | 0, _, _ => throwError "invalid page tree"
  | k+1, i, j => do
    if i+1 == j then return ← leaf i
    let m := (i+j)/2
    let l ← emitRange leaf k i m
    let r ← emitRange leaf k m j
    let term ← `(Direct300.Kernel.Segment.join $l $r)
    if j-i < namedSpan then return term
    let id := mkIdent (spanName i j)
    elabCommand (← `(def $id := $term))
    return id

def emitBody (s : Slice) (leaf : Nat → CommandElabM (TSyntax `term)) : CommandElabM Unit := do
  unless 0 < s.pages do throwError "empty page range"
  let term ← emitRange leaf (s.pages.log2+2) 0 s.pages
  let lo := natLit s.lower
  let hi := natLit s.upper
  let root := mkIdent `bodyTree
  let bodyId := mkIdent `body
  let pagesId := mkIdent `body_pages
  elabCommand (← `(def $root : Direct300.Kernel.Segment $lo $hi := $term))
  elabCommand (← `(def $bodyId := Direct300.Kernel.Segment.pack $root))
  elabCommand (← `(def $pagesId : Direct300.Pages (Direct300.Kernel.Pack.rows $bodyId) :=
    Direct300.Kernel.Segment.pages $root))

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
  emitBody s (segmentAt s patch)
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
