import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0691
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5744099328
theorem step0 : Link 5744099328 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5744099328 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5744099328 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5744099328 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5744099328 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5744099328 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5744099328 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5744099328 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5744099328 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2739 (select marks 7) ⟨6315730508064323342816,6315733885187203128565,24707602083284,24707616581927,Data.p0691,true⟩) 6318035844885612620637 6318039223398350488363 24708003435654 24708017938393 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2739 ⟨6315730508064323342816,6315733885187203128565,24707602083284,24707616581927,Data.p0691,true⟩) 6318035844885612620637 6318039223398350488363 24708003435654 24708017938393 = true :=
  finish (i:=2739) mask leaf

end Psi094.Range34.Chunks.C0691
