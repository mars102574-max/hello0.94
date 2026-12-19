import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0736
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5838471168
theorem step0 : Link 5838471168 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5838471168 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5838471168 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5838471168 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5838471168 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5838471168 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5838471168 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5838471168 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5838471168 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2784 (select marks 7) ⟨6419474492331380365409,6419477932337867555595,24725519450217,24725534133180,Data.p0736,true⟩) 6421782786320089499823 6421786227733913162746 24725914316333 24725929003392 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2784 ⟨6419474492331380365409,6419477932337867555595,24725519450217,24725534133180,Data.p0736,true⟩) 6421782786320089499823 6421786227733913162746 24725914316333 24725929003392 = true :=
  finish (i:=2784) mask leaf

end Psi094.Range34.Chunks.C0736
