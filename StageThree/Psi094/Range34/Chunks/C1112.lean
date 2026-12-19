import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1112
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6627000320
theorem step0 : Link 6627000320 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6627000320 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6627000320 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6627000320 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6627000320 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6627000320 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6627000320 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6627000320 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6627000320 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3160 (select marks 7) ⟨7286485306535849846720,7286489300862399725927,24864808255726,24864824478785,Data.p1112,true⟩) 7288794181749164476952 7288798177614805582619 24865156144893 24865172372048 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3160 ⟨7286485306535849846720,7286489300862399725927,24864808255726,24864824478785,Data.p1112,true⟩) 7288794181749164476952 7288798177614805582619 24865156144893 24865172372048 = true :=
  finish (i:=3160) mask leaf

end Psi094.Range34.Chunks.C1112
