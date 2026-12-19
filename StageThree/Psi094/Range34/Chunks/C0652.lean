import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0652
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5662310400
theorem step0 : Link 5662310400 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5662310400 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5662310400 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5662310400 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5662310400 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5662310400 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5662310400 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5662310400 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5662310400 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2700 (select marks 7) ⟨6225778741431429951906,6225782064345345113863,24691833955135,24691848294034,Data.p0652,true⟩) 6228084891313973527164 6228088215604543791117 24692241103783 24692255446778 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2700 ⟨6225778741431429951906,6225782064345345113863,24691833955135,24691848294034,Data.p0652,true⟩) 6228084891313973527164 6228088215604543791117 24692241103783 24692255446778 = true :=
  finish (i:=2700) mask leaf

end Psi094.Range34.Chunks.C0652
