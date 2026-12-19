import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0735
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5836374016
theorem step0 : Link 5836374016 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5836374016 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5836374016 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5836374016 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5836374016 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5836374016 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5836374016 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5836374016 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5836374016 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2783 (select marks 7) ⟨6417167681641861139946,6417171120242465873421,24725124442238,24725139121105,Data.p0735,true⟩) 6419474492331380365409 6419477932337867555595 24725519450217 24725534133180 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2783 ⟨6417167681641861139946,6417171120242465873421,24725124442238,24725139121105,Data.p0735,true⟩) 6419474492331380365409 6419477932337867555595 24725519450217 24725534133180 = true :=
  finish (i:=2783) mask leaf

end Psi094.Range34.Chunks.C0735
