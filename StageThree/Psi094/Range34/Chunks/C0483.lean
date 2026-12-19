import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0483
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5307891712
theorem step0 : Link 5307891712 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5307891712 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5307891712 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5307891712 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5307891712 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5307891712 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5307891712 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5307891712 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5307891712 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2531 (select marks 7) ⟨5836085034932655870450,5836088129890343342545,24620764920954,24620778567629,Data.p0483,true⟩) 5838388918685702693604 5838392014960317181304 24621199250549 24621212901320 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2531 ⟨5836085034932655870450,5836088129890343342545,24620764920954,24620778567629,Data.p0483,true⟩) 5838388918685702693604 5838392014960317181304 24621199250549 24621212901320 = true :=
  finish (i:=2531) mask leaf

end Psi094.Range34.Chunks.C0483
