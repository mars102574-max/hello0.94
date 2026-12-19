import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1276
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6970933248
theorem step0 : Link 6970933248 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6970933248 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6970933248 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6970933248 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6970933248 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6970933248 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6970933248 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6970933248 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6970933248 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6970933248 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6970933248 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3324 (select marks 9) ⟨7664618120092661282220,7664622371786698197688,24920439668515,24920456563318,Data.p1276,true⟩) 7666921095472081170954 7666925348758987448604 24920770395929 24920787294828 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3324 ⟨7664618120092661282220,7664622371786698197688,24920439668515,24920456563318,Data.p1276,true⟩) 7666921095472081170954 7666925348758987448604 24920770395929 24920787294828 = true :=
  finish (i:=3324) mask leaf

end Psi094.Range34.Chunks.C1276
