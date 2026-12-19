import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1054
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6505365504
theorem step0 : Link 6505365504 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6505365504 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6505365504 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6505365504 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6505365504 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6505365504 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6505365504 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6505365504 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6505365504 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3102 (select marks 7) ⟨7152705152747957812695,7152709057967658974405,24844439988964,24844455974455,Data.p1054,true⟩) 7155011192820328282658 7155015099556862975982 24844794381829 24844810371416 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3102 ⟨7152705152747957812695,7152709057967658974405,24844439988964,24844455974455,Data.p1054,true⟩) 7155011192820328282658 7155015099556862975982 24844794381829 24844810371416 = true :=
  finish (i:=3102) mask leaf

end Psi094.Range34.Chunks.C1054
