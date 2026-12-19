import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0756
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5880414208
theorem step0 : Link 5880414208 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5880414208 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5880414208 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5880414208 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5880414208 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5880414208 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5880414208 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5880414208 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5880414208 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2804 (select marks 7) ⟨6465598938181032249759,6465602406463242807736,24733389953888,24733404718771,Data.p0756,true⟩) 6467893955270352853553 6467897424958529214492 24733782004030 24733796773009 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2804 ⟨6465598938181032249759,6465602406463242807736,24733389953888,24733404718771,Data.p0756,true⟩) 6467893955270352853553 6467897424958529214492 24733782004030 24733796773009 = true :=
  finish (i:=2804) mask leaf

end Psi094.Range34.Chunks.C0756
