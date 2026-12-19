import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0996
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6383730688
theorem step0 : Link 6383730688 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6383730688 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6383730688 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6383730688 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6383730688 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6383730688 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6383730688 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6383730688 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6383730688 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3044 (select marks 7) ⟨7019002847035819836725,7019006664782917479839,24823687264669,24823703012592,Data.p0996,true⟩) 7021309666995538866449 7021313486240896577083 24824048409036 24824064161055 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3044 ⟨7019002847035819836725,7019006664782917479839,24823687264669,24823703012592,Data.p0996,true⟩) 7021309666995538866449 7021313486240896577083 24824048409036 24824064161055 = true :=
  finish (i:=3044) mask leaf

end Psi094.Range34.Chunks.C0996
