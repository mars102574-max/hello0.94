import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1775
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8017412096
theorem step0 : Link 8017412096 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8017412096 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8017412096 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8017412096 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8017412096 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8017412096 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8017412096 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8017412096 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8017412096 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8017412096 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8017412096 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3823 (select marks 9) ⟨8815228585028762304087,8815233678894357127935,25074223340742,25074242279449,Data.p1775,true⟩) 8817536906173917395070 8817542001809031712252 25074510905013 25074529847816 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3823 ⟨8815228585028762304087,8815233678894357127935,25074223340742,25074242279449,Data.p1775,true⟩) 8817536906173917395070 8817542001809031712252 25074510905013 25074529847816 = true :=
  finish (i:=3823) mask leaf

end Psi094.Range34.Chunks.C1775
