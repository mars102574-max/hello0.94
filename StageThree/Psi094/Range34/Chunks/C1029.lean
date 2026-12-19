import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1029
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6452936704
theorem step0 : Link 6452936704 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6452936704 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6452936704 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6452936704 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6452936704 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6452936704 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6452936704 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6452936704 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6452936704 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3077 (select marks 7) ⟨7095062459743806455466,7095066327162036896309,24835542838188,24835558721279,Data.p1029,true⟩) 7097360744937198539109 7097364613858426207647 24835900109976 24835915997163 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3077 ⟨7095062459743806455466,7095066327162036896309,24835542838188,24835558721279,Data.p1029,true⟩) 7097360744937198539109 7097364613858426207647 24835900109976 24835915997163 = true :=
  finish (i:=3077) mask leaf

end Psi094.Range34.Chunks.C1029
