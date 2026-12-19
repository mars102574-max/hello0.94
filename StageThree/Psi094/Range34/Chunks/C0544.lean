import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0544
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5435817984
theorem step0 : Link 5435817984 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5435817984 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5435817984 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5435817984 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5435817984 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5435817984 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5435817984 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5435817984 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5435817984 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2592 (select marks 7) ⟨5976707916840238611481,5976711092948816666917,24646949965681,24646963862212,Data.p0544,true⟩) 5979020584663714774021 5979023762115272396074 24647374075694 24647387976321 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2592 ⟨5976707916840238611481,5976711092948816666917,24646949965681,24646963862212,Data.p0544,true⟩) 5979020584663714774021 5979023762115272396074 24647374075694 24647387976321 = true :=
  finish (i:=2592) mask leaf

end Psi094.Range34.Chunks.C0544
