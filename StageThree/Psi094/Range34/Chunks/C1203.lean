import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1203
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6817841152
theorem step0 : Link 6817841152 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6817841152 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6817841152 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6817841152 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6817841152 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6817841152 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6817841152 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6817841152 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6817841152 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3251 (select marks 7) ⟨7496312254685893220087,7496316390614571056191,24896023837443,24896040433238,Data.p1203,true⟩) 7498620243805182247126 7498624381304415146743 24896361990135 24896378590026 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3251 ⟨7496312254685893220087,7496316390614571056191,24896023837443,24896040433238,Data.p1203,true⟩) 7498620243805182247126 7498624381304415146743 24896361990135 24896378590026 = true :=
  finish (i:=3251) mask leaf

end Psi094.Range34.Chunks.C1203
