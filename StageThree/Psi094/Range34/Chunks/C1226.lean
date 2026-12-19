import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1226
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6866075648
theorem step0 : Link 6866075648 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6866075648 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6866075648 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6866075648 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6866075648 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6866075648 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6866075648 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6866075648 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6866075648 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6866075648 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6866075648 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3274 (select marks 9) ⟨7549328940003327711811,7549333112100898762299,24903775158170,24903791848173,Data.p1226,true⟩) 7551639453139090073387 7551643626815722329835 24904110935669 24904127629768 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3274 ⟨7549328940003327711811,7549333112100898762299,24903775158170,24903791848173,Data.p1226,true⟩) 7551639453139090073387 7551643626815722329835 24904110935669 24904127629768 = true :=
  finish (i:=3274) mask leaf

end Psi094.Range34.Chunks.C1226
