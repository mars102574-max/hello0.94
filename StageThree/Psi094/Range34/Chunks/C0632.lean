import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0632
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5620367360
theorem step0 : Link 5620367360 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5620367360 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5620367360 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5620367360 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5620367360 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5620367360 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5620367360 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5620367360 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5620367360 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2680 (select marks 7) ⟨6179661800015818693905,6179665095472802411742,24683659159548,24683673416527,Data.p0632,true⟩) 6181969321652801004068 6181972618480208010907 24684069346071 24684083607146 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2680 ⟨6179661800015818693905,6179665095472802411742,24683659159548,24683673416527,Data.p0632,true⟩) 6181969321652801004068 6181972618480208010907 24684069346071 24684083607146 = true :=
  finish (i:=2680) mask leaf

end Psi094.Range34.Chunks.C0632
