import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0731
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5827985408
theorem step0 : Link 5827985408 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5827985408 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5827985408 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5827985408 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5827985408 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5827985408 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5827985408 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5827985408 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5827985408 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2779 (select marks 7) ⟨6407941907540671874499,6407945340521918393506,24723542989682,24723557652165,Data.p0731,true⟩) 6410243403468131567904 6410246837850633770904 24723938566124 24723953232703 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2779 ⟨6407941907540671874499,6407945340521918393506,24723542989682,24723557652165,Data.p0731,true⟩) 6410243403468131567904 6410246837850633770904 24723938566124 24723953232703 = true :=
  finish (i:=2779) mask leaf

end Psi094.Range34.Chunks.C0731
