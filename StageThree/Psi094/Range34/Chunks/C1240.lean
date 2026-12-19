import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1240
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6895435776
theorem step0 : Link 6895435776 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6895435776 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6895435776 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6895435776 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6895435776 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6895435776 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6895435776 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6895435776 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6895435776 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6895435776 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6895435776 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3288 (select marks 9) ⟨7581602201465470273357,7581606395815319067709,24908466737208,24908483484555,Data.p1240,true⟩) 7583913261874713456204 7583917457810283298595 24908801085201 24908817836644 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3288 ⟨7581602201465470273357,7581606395815319067709,24908466737208,24908483484555,Data.p1240,true⟩) 7583913261874713456204 7583917457810283298595 24908801085201 24908817836644 = true :=
  finish (i:=3288) mask leaf

end Psi094.Range34.Chunks.C1240
