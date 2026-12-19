import Psi094.Range32.Kernel
namespace Psi094.Range32
open Buthe.Opt.Stage3MidRangeKernel

/-- Kept separate to make the proof parametric in the output state. -/
def finalOK (w : WalkState) (ql qh ml mh : Nat) : Bool :=
  match w with
  | ⟨a,b,c,d,r,k⟩ =>
    k && r.isEmpty && Nat.beq a ql && Nat.beq b qh && Nat.beq c ml && Nat.beq d mh

end Psi094.Range32
