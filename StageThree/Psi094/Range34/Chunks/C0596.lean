import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0596
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5544869888
theorem step0 : Link 5544869888 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5544869888 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5544869888 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5544869888 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5544869888 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5544869888 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5544869888 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5544869888 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5544869888 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2644 (select marks 7) ⟨6096620314123508183748,6096623560401497671148,24668789593882,24668803703405,Data.p0596,true⟩) 6098920636424334694762 6098923884056141469995 24669205364373 24669219477992 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2644 ⟨6096620314123508183748,6096623560401497671148,24668789593882,24668803703405,Data.p0596,true⟩) 6098920636424334694762 6098923884056141469995 24669205364373 24669219477992 = true :=
  finish (i:=2644) mask leaf

end Psi094.Range34.Chunks.C0596
