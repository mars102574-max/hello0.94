import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1688
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7834959872
theorem step0 : Link 7834959872 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7834959872 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7834959872 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7834959872 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7834959872 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7834959872 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7834959872 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7834959872 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7834959872 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7834959872 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7834959872 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3736 (select marks 9) ⟨8614595016801522797439,8614599956894631533141,25048912874696,25048931457051,Data.p1688,true⟩) 8616906381233882995851 8616911323072507038811 25049207134622 25049225721073 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3736 ⟨8614595016801522797439,8614599956894631533141,25048912874696,25048931457051,Data.p1688,true⟩) 8616906381233882995851 8616911323072507038811 25049207134622 25049225721073 = true :=
  finish (i:=3736) mask leaf

end Psi094.Range34.Chunks.C1688
