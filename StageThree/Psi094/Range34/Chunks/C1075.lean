import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1075
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6549405696
theorem step0 : Link 6549405696 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6549405696 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6549405696 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6549405696 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6549405696 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6549405696 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6549405696 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6549405696 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6549405696 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3123 (select marks 7) ⟨7201150943803259220317,7201154881095220447166,24851858356219,24851874427726,Data.p1075,true⟩) 7203454263406164038375 7203458202350025038470 24852210366404 24852226442007 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3123 ⟨7201150943803259220317,7201154881095220447166,24851858356219,24851874427726,Data.p1075,true⟩) 7203454263406164038375 7203458202350025038470 24852210366404 24852226442007 = true :=
  finish (i:=3123) mask leaf

end Psi094.Range34.Chunks.C1075
