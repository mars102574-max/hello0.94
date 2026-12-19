import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1134
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6673137664
theorem step0 : Link 6673137664 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6673137664 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6673137664 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6673137664 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6673137664 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6673137664 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6673137664 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6673137664 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6673137664 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3182 (select marks 7) ⟨7337206755219766937031,7337210783574965550574,24872436504854,24872452818025,Data.p1134,true⟩) 7339515766550338694205 7339519796452466047580 24872781989115 24872798306382 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3182 ⟨7337206755219766937031,7337210783574965550574,24872436504854,24872452818025,Data.p1134,true⟩) 7339515766550338694205 7339519796452466047580 24872781989115 24872798306382 = true :=
  finish (i:=3182) mask leaf

end Psi094.Range34.Chunks.C1134
