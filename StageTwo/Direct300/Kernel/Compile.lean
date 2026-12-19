import Direct300.Kernel.Emit
import Direct300.Kernel.Choose

/-! Compile a slice in its schedule namespace. Numeric arguments supply only
the requested bounds. The kernel proves the signed brackets, checks both
Turing integrals, and matches the result against the imported schedule. -/
namespace Direct300.Kernel
open Lean Elab Command
set_option autoImplicit false

private def spanName (i j : Nat) : Name :=
  Name.mkSimple ("page_" ++ toString i ++ "_" ++ toString j)

private def emitRange (s : Slice) (d : Nat) (fine : Bool) :
    Nat → Nat → Nat → Name → CommandElabM Unit
  | 0, _, _, _ => throwError "invalid page tree"
  | k+1, i, j, name => do
    if i+1 == j then
      let lo := cut s i
      let hi := cut s j
      let ps := scan lo hi d fine
      unless Psi094.Shard.inside (lo*unit) (hi*unit) (data ps) do
        throwError "overlapping or out-of-range brackets on page {i}"
      emitPack name lo hi ps
    else
      let m := (i+j)/2
      let l := spanName i m
      let r := spanName m j
      emitRange s d fine k i m l
      emitRange s d fine k m j r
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
  elabCommand (← `(theorem $closed : Psi094.Shard.Sealed
      (Direct300.Slice.lower $spec) (Direct300.Slice.upper $spec)
      (Direct300.Slice.expected $spec) $rowsId :=
    Direct300.Certified.complete $receipt))

def emitSlice (s : Slice) (fine : Bool) : CommandElabM Unit := do
  unless s.lower < s.upper && s.prefixLo + s.expected == s.prefixHi && s.expected > 0 do
    throwError "inconsistent slice bounds"
  let some l := buffer true s.lower s.prefixLo
    | throwError "no certified lower Turing bound at {s.lower}"
  let some r := buffer false s.upper s.prefixHi
    | throwError "no certified upper Turing bound at {s.upper}"
  let some d := density s
    | throwError "no sampling density reproduced the required count {s.expected}"
  emitPack `leftGuard l.lo l.hi l.points
  emitPack `rightGuard r.lo r.hi r.points
  emitRange s d fine (s.pages.log2+2) 0 s.pages `body
  finishSlice

elab "direct300_slice " a:num b:num l:num r:num : command => do
  emitSlice ⟨a.getNat,b.getNat,l.getNat,r.getNat,r.getNat-l.getNat⟩ true

/-- Finish an independently compiled body and two separately compiled guards. -/
elab "direct300_finish" : command => finishSlice

end Direct300.Kernel
