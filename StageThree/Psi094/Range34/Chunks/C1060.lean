import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1060
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6517948416
theorem step0 : Link 6517948416 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6517948416 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6517948416 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6517948416 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6517948416 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6517948416 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6517948416 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6517948416 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6517948416 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3108 (select marks 7) ⟨7166556913766017258794,7166560828230763072948,24846564634744,24846580644811,Data.p1060,true⟩) 7168867623436815884469 7168871539423575410007 24846918343558 24846934357721 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3108 ⟨7166556913766017258794,7166560828230763072948,24846564634744,24846580644811,Data.p1060,true⟩) 7168867623436815884469 7168871539423575410007 24846918343558 24846934357721 = true :=
  finish (i:=3108) mask leaf

end Psi094.Range34.Chunks.C1060
