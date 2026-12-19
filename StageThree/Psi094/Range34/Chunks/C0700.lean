import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0700
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5762973696
theorem step0 : Link 5762973696 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5762973696 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5762973696 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5762973696 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5762973696 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5762973696 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5762973696 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5762973696 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5762973696 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2748 (select marks 7) ⟨6336480800516258958116,6336484190160142568613,24711208991276,24711223526783,Data.p0700,true⟩) 6338780468903068236076 6338783859936186559867 24711609029405 24711623569008 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2748 ⟨6336480800516258958116,6336484190160142568613,24711208991276,24711223526783,Data.p0700,true⟩) 6338780468903068236076 6338783859936186559867 24711609029405 24711623569008 = true :=
  finish (i:=2748) mask leaf

end Psi094.Range34.Chunks.C0700
