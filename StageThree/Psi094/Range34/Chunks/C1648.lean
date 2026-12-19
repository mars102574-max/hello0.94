import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1648
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7751073792
theorem step0 : Link 7751073792 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7751073792 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7751073792 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7751073792 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7751073792 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7751073792 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7751073792 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7751073792 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7751073792 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7751073792 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7751073792 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3696 (select marks 9) ⟨8522335306658239604737,8522340177410407357665,25037077429310,25037095847825,Data.p1648,true⟩) 8524640208615881279628 8524645081090568031602 25037374873465 25037393296076 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3696 ⟨8522335306658239604737,8522340177410407357665,25037077429310,25037095847825,Data.p1648,true⟩) 8524640208615881279628 8524645081090568031602 25037374873465 25037393296076 = true :=
  finish (i:=3696) mask leaf

end Psi094.Range34.Chunks.C1648
