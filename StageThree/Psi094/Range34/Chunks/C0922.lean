import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0922
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6228541440
theorem step0 : Link 6228541440 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6228541440 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6228541440 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6228541440 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6228541440 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6228541440 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6228541440 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6228541440 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6228541440 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2970 (select marks 7) ⟨6848383544235902006159,6848387252106198508036,24796627932881,24796643377700,Data.p0922,true⟩) 6850682196426751118961 6850685905762944324963 24796998074008 24797013522923 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2970 ⟨6848383544235902006159,6848387252106198508036,24796627932881,24796643377700,Data.p0922,true⟩) 6850682196426751118961 6850685905762944324963 24796998074008 24797013522923 = true :=
  finish (i:=2970) mask leaf

end Psi094.Range34.Chunks.C0922
