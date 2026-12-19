import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1409
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7249854464
theorem step0 : Link 7249854464 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7249854464 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7249854464 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7249854464 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7249854464 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7249854464 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7249854464 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7249854464 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7249854464 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7249854464 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7249854464 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3457 (select marks 9) ⟨7971286179396275966922,7971290646813450266068,24963575686627,24963593126198,Data.p1409,true⟩) 7973592191903205564315 7973596660962423263086 24963893691812 24963911135479 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3457 ⟨7971286179396275966922,7971290646813450266068,24963575686627,24963593126198,Data.p1409,true⟩) 7973592191903205564315 7973596660962423263086 24963893691812 24963911135479 = true :=
  finish (i:=3457) mask leaf

end Psi094.Range34.Chunks.C1409
