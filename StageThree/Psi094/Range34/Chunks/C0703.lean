import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0703
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5769265152
theorem step0 : Link 5769265152 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5769265152 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5769265152 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5769265152 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5769265152 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5769265152 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5769265152 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5769265152 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5769265152 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2751 (select marks 7) ⟨6343394188604921349115,6343397582426739004572,24712408669282,24712423217077,Data.p0703,true⟩) 6345696724107039687726 6345700119321031070873 24712808271241 24712822823132 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2751 ⟨6343394188604921349115,6343397582426739004572,24712408669282,24712423217077,Data.p0703,true⟩) 6345696724107039687726 6345700119321031070873 24712808271241 24712822823132 = true :=
  finish (i:=2751) mask leaf

end Psi094.Range34.Chunks.C0703
