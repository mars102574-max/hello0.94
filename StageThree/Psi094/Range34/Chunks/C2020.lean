import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2020
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8531214336
theorem step0 : Link 8531214336 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8531214336 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8531214336 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8531214336 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8531214336 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8531214336 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8531214336 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8531214336 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8531214336 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8531214336 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8531214336 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4068 (select marks 9) ⟨9380170777565663996698,9380176317992392560314,25142520012063,25142539954290,Data.p2020,true⟩) 9382480218435128719252 9382485760725765313908 25142790259415 25142810205738 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4068 ⟨9380170777565663996698,9380176317992392560314,25142520012063,25142539954290,Data.p2020,true⟩) 9382480218435128719252 9382485760725765313908 25142790259415 25142810205738 = true :=
  finish (i:=4068) mask leaf

end Psi094.Range34.Chunks.C2020
