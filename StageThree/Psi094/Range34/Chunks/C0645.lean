import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0645
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5647630336
theorem step0 : Link 5647630336 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5647630336 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5647630336 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5647630336 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5647630336 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5647630336 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5647630336 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5647630336 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5647630336 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2693 (select marks 7) ⟨6209642930403182319943,6209646243694046206729,24688979685234,24688993995461,Data.p0645,true⟩) 6211947011440444624135 6211950326104303360512 24689387892007 24689402206330 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2693 ⟨6209642930403182319943,6209646243694046206729,24688979685234,24688993995461,Data.p0645,true⟩) 6211947011440444624135 6211950326104303360512 24689387892007 24689402206330 = true :=
  finish (i:=2693) mask leaf

end Psi094.Range34.Chunks.C0645
