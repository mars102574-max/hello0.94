import Psi094.Range32.Parallel

namespace Psi094.Range32.Chunks.C1026
open Psi094.Range32.Data Psi094.Range32.Parallel
open Psi094.Range34 (walk Link select)
set_option maxHeartbeats 0
set_option maxRecDepth 262144

def marks : List Nat := proposeMask32 3225419776
theorem step0 : Link 3225419776 a 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 3225419776 b (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 3225419776 c (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 3225419776 d (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 3225419776 (a ++ b ++ c ++ d) 0 (select marks 3) :=
  ((step0.chain step1).chain step2).chain step3

theorem leaf : finalOK (walk 1538 (select marks 3) ⟨3546375507060331148625,3546377333129266513128,24073065828135,24073075407482,p1026,true⟩) 3548680705705638737511 3548682532918139867948 24073780490518 24073790073961 = true := by decide +kernel

theorem ok : finalOK (runWide bank 1538 ⟨3546375507060331148625,3546377333129266513128,24073065828135,24073075407482,p1026,true⟩) 3548680705705638737511 3548682532918139867948 24073780490518 24073790073961 = true :=
  Parallel.done (i:=1538) mask leaf

end Psi094.Range32.Chunks.C1026
