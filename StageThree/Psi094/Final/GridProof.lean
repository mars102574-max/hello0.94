import Psi094.Final.SweepGrid
import Lean.Elab.Command

/-! Each leaf becomes a separate kernel reduction. Internal nodes only join
proofs with the same job and exactly matching endpoints. -/
namespace Psi094.Final.Eval
open Lean Elab Command
set_option autoImplicit false

private def childName (root : Name) (l u : Nat) : Name :=
  Name.mkSimple (root.toString ++ "_" ++ toString l ++ "_" ++ toString u)

private def emit (root : Name) (task : Ident) (width : Nat) :
    Nat → Nat → Nat → Name → CommandElabM Unit
  | 0, _, _, _ => throwError "grid subdivision exhausted"
  | fuel+1, l, u, dst => do
    let id := mkIdent dst
    let lo := Syntax.mkNumLit (toString l)
    let hi := Syntax.mkNumLit (toString u)
    if u ≤ l+width then
      elabCommand (← `(theorem $id : Psi094.Final.Eval.Job.Span $task $lo $hi :=
        Psi094.Final.Eval.Job.checked (by decide +kernel)))
    else
      let m := (l+u)/2
      let left := childName root l m
      let right := childName root m u
      emit root task width fuel l m left
      emit root task width fuel m u right
      let p := mkIdent left
      let q := mkIdent right
      elabCommand (← `(theorem $id : Psi094.Final.Eval.Job.Span $task $lo $hi :=
        Psi094.Final.Eval.Job.Span.join $p $q))

def emitSpan (id : Ident) (task : Ident) (a b width : Nat) : CommandElabM Unit := do
  unless a < b && 0 < width do throwError "the grid interval and chunk size must be positive"
  emit id.getId task width ((b-a).log2+2) a b id.getId

/-- Prove a reusable half-open span [a,b). -/
elab "grid_span " id:ident task:ident a:num b:num width:num : command =>
  emitSpan id task a.getNat b.getNat width.getNat

/-- Prove all the cells. The last application type-checks the upper endpoint
against the number of cells in the actual lattice. -/
elab "grid_proof " id:ident task:ident n:num width:num : command => do
  let spanId := mkIdent (childName id.getId 0 n.getNat)
  emitSpan spanId task 0 n.getNat width.getNat
  elabCommand (← `(theorem $id : Psi094.Final.Eval.Job.Passed $task :=
    Psi094.Final.Eval.Job.passed $spanId))

end Psi094.Final.Eval
