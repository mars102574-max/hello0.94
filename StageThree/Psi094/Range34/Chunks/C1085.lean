import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1085
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6570377216
theorem step0 : Link 6570377216 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6570377216 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6570377216 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6570377216 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6570377216 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6570377216 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6570377216 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6570377216 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6570377216 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3133 (select marks 7) ⟨7224207863847490098638,7224211816527920704140,24855373396904,24855389509371,Data.p1085,true⟩) 7226512901166915973804 7226516855503425360388 24855724283702 24855740400265 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3133 ⟨7224207863847490098638,7224211816527920704140,24855373396904,24855389509371,Data.p1085,true⟩) 7226512901166915973804 7226516855503425360388 24855724283702 24855740400265 = true :=
  finish (i:=3133) mask leaf

end Psi094.Range34.Chunks.C1085
