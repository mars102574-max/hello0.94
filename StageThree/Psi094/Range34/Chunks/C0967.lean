import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0967
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6322913280
theorem step0 : Link 6322913280 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6322913280 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6322913280 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6322913280 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6322913280 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6322913280 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6322913280 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6322913280 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6322913280 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3015 (select marks 7) ⟨6952152422993454569172,6952156197505576298579,24813162141391,24813177770530,Data.p0967,true⟩) 6954453215527215618171 6954456991521740100738 24813526758900 24813542392135 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3015 ⟨6952152422993454569172,6952156197505576298579,24813162141391,24813177770530,Data.p0967,true⟩) 6954453215527215618171 6954456991521740100738 24813526758900 24813542392135 = true :=
  finish (i:=3015) mask leaf

end Psi094.Range34.Chunks.C0967
