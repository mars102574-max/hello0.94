import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2059
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8613003264
theorem step0 : Link 8613003264 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8613003264 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8613003264 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8613003264 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8613003264 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8613003264 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8613003264 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8613003264 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8613003264 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8613003264 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8613003264 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4107 (select marks 9) ⟨9470118680748305044773,9470124294115116044724,25153010746263,25153030848234,Data.p2059,true⟩) 9472427274071023766386 9472432889315238374945 25153278427636 25153298533703 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4107 ⟨9470118680748305044773,9470124294115116044724,25153010746263,25153030848234,Data.p2059,true⟩) 9472427274071023766386 9472432889315238374945 25153278427636 25153298533703 = true :=
  finish (i:=4107) mask leaf

end Psi094.Range34.Chunks.C2059
