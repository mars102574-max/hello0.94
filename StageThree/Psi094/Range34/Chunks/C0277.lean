import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0277
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4875878400
theorem step0 : Link 4875878400 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4875878400 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4875878400 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4875878400 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4875878400 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4875878400 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4875878400 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4875878400 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4875878400 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2325 (select marks 7) ⟨5361078626727358433239,5361081457104629031397,24527423002812,24527435805711,Data.p0277,true⟩) 5363386017176951995123 5363388848802254804834 24527895806909 24527908613904 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2325 ⟨5361078626727358433239,5361081457104629031397,24527423002812,24527435805711,Data.p0277,true⟩) 5363386017176951995123 5363388848802254804834 24527895806909 24527908613904 = true :=
  finish (i:=2325) mask leaf

end Psi094.Range34.Chunks.C0277
