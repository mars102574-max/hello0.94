import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1217
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6847201280
theorem step0 : Link 6847201280 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6847201280 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6847201280 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6847201280 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6847201280 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6847201280 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6847201280 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6847201280 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6847201280 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6847201280 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6847201280 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3265 (select marks 9) ⟨7528591469412177953997,7528595627338491572653,24900748537265,24900765190404,Data.p1217,true⟩) 7530896422774473805365 7530900582275516214228 24901085240204 24901101897439 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3265 ⟨7528591469412177953997,7528595627338491572653,24900748537265,24900765190404,Data.p1217,true⟩) 7530896422774473805365 7530900582275516214228 24901085240204 24901101897439 = true :=
  finish (i:=3265) mask leaf

end Psi094.Range34.Chunks.C1217
