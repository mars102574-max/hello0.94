import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0557
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5463080960
theorem step0 : Link 5463080960 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5463080960 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5463080960 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5463080960 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5463080960 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5463080960 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5463080960 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5463080960 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5463080960 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2605 (select marks 7) ⟨6006712947674720121544,6006716141308195394498,24652450676538,24652464626317,Data.p0557,true⟩) 6009016664937866966822 6009019859913608688286 24652872670465 24652886624340 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2605 ⟨6006712947674720121544,6006716141308195394498,24652450676538,24652464626317,Data.p0557,true⟩) 6009016664937866966822 6009019859913608688286 24652872670465 24652886624340 = true :=
  finish (i:=2605) mask leaf

end Psi094.Range34.Chunks.C0557
