import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0767
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5903482880
theorem step0 : Link 5903482880 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5903482880 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5903482880 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5903482880 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5903482880 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5903482880 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5903482880 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5903482880 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5903482880 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2815 (select marks 7) ⟨6490936873048046288573,6490940356872051230115,24737694836008,24737709645947,Data.p0767,true⟩) 6493246278747791782315 6493249763990643970652 24738085354431 24738100168466 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2815 ⟨6490936873048046288573,6490940356872051230115,24737694836008,24737709645947,Data.p0767,true⟩) 6493246278747791782315 6493249763990643970652 24738085354431 24738100168466 = true :=
  finish (i:=2815) mask leaf

end Psi094.Range34.Chunks.C0767
