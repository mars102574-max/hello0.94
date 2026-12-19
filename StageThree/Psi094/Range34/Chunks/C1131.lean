import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1131
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6666846208
theorem step0 : Link 6666846208 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6666846208 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6666846208 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6666846208 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6666846208 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6666846208 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6666846208 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6666846208 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6666846208 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3179 (select marks 7) ⟨7330280125252497747786,7330284148968291192535,24871399400244,24871415701127,Data.p1131,true⟩) 7332595320414687696274 7332599345679491569847 24871745210487 24871761515466 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3179 ⟨7330280125252497747786,7330284148968291192535,24871399400244,24871415701127,Data.p1131,true⟩) 7332595320414687696274 7332599345679491569847 24871745210487 24871761515466 = true :=
  finish (i:=3179) mask leaf

end Psi094.Range34.Chunks.C1131
