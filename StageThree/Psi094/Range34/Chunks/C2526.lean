import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2526
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9592373248
theorem step0 : Link 9592373248 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9592373248 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9592373248 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9592373248 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9592373248 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9592373248 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9592373248 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9592373248 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9592373248 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9592373248 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9592373248 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4574 (select marks 9) ⟨10546921591741960056634,10546928120344724859820,25271421755388,25271443770191,Data.p2526,true⟩) 10549228466519039736167 10549234997169430070778 25271662109531 25271684128430 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4574 ⟨10546921591741960056634,10546928120344724859820,25271421755388,25271443770191,Data.p2526,true⟩) 10549228466519039736167 10549234997169430070778 25271662109531 25271684128430 = true :=
  finish (i:=4574) mask leaf

end Psi094.Range34.Chunks.C2526
