import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2460
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9453961216
theorem step0 : Link 9453961216 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9453961216 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9453961216 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9453961216 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9453961216 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9453961216 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9453961216 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9453961216 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9453961216 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9453961216 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9453961216 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4508 (select marks 9) ⟨10394739721618883119926,10394746116085772101009,25255441071517,25255462815984,Data.p2460,true⟩) 10397045794429223669602 10397052190918567900178 25255684944249 25255706692812 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4508 ⟨10394739721618883119926,10394746116085772101009,25255441071517,25255462815984,Data.p2460,true⟩) 10397045794429223669602 10397052190918567900178 25255684944249 25255706692812 = true :=
  finish (i:=4508) mask leaf

end Psi094.Range34.Chunks.C2460
