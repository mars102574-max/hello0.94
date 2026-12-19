import Psi094.Final.FourierCheck
import Lean.Elab.Command

namespace Psi094.Final.Eval
open Lean Elab Command
set_option autoImplicit false

private def childName (root : Name) (l u : Nat) : Name :=
  Name.mkSimple (root.toString ++ "_" ++ toString l ++ "_" ++ toString u)

private def emit (batch : Bool) (root : Name) (task : Ident) (width : Nat) :
    Nat → Nat → Nat → Name → CommandElabM Unit
  | 0, _, _, _ => throwError "grid subdivision exhausted"
  | fuel+1, l, u, dst => do
    let id := mkIdent dst
    let lo := Syntax.mkNumLit (toString l)
    let hi := Syntax.mkNumLit (toString u)
    let stride := (u-l+3)/4
    if batch && width < u-l && stride ≤ width && l+3*stride < u then
      let size := Syntax.mkNumLit (toString stride)
      elabCommand (← `(theorem $id : Psi094.Final.Eval.Fourier.Program.Span $task $lo $hi :=
        Psi094.Final.Eval.Fourier.Program.checked_four (w:=$size) (by decide +kernel)))
    else if u ≤ l+width then
      if batch then
        elabCommand (← `(theorem $id : Psi094.Final.Eval.Fourier.Program.Span $task $lo $hi :=
          Psi094.Final.Eval.Fourier.Program.checked (by decide +kernel)))
      else
        elabCommand (← `(theorem $id : Psi094.Final.Eval.Job.Span $task $lo $hi :=
          Psi094.Final.Eval.Job.checked (by decide +kernel)))
    else
      let m := (l+u)/2
      let left := childName root l m
      let right := childName root m u
      emit batch root task width fuel l m left
      emit batch root task width fuel m u right
      let p := mkIdent left
      let q := mkIdent right
      if batch then
        elabCommand (← `(theorem $id : Psi094.Final.Eval.Fourier.Program.Span $task $lo $hi :=
          Psi094.Final.Eval.Fourier.Program.Span.join $p $q))
      else
        elabCommand (← `(theorem $id : Psi094.Final.Eval.Job.Span $task $lo $hi :=
          Psi094.Final.Eval.Job.Span.join $p $q))

def emitSpan (id : Ident) (task : Ident) (a b width : Nat)
    (batch : Bool := false) : CommandElabM Unit := do
  unless a < b && 0 < width do throwError "the grid interval and chunk size must be positive"
  emit batch id.getId task width ((b-a).log2+2) a b id.getId

elab "grid_span " id:ident task:ident a:num b:num width:num : command =>
  emitSpan id task a.getNat b.getNat width.getNat

elab "grid_proof " id:ident task:ident n:num width:num : command => do
  let spanId := mkIdent (childName id.getId 0 n.getNat)
  emitSpan spanId task 0 n.getNat width.getNat
  elabCommand (← `(theorem $id : Psi094.Final.Eval.Job.Passed $task :=
    Psi094.Final.Eval.Job.passed $spanId))

elab "fourier_grid " id:ident task:ident n:num width:num : command => do
  let spanId := mkIdent (childName id.getId 0 n.getNat)
  emitSpan spanId task 0 n.getNat width.getNat true
  elabCommand (← `(theorem $id : Psi094.Final.Eval.Fourier.Program.Passed $task :=
    Psi094.Final.Eval.Fourier.Program.passed $spanId))

end Psi094.Final.Eval
