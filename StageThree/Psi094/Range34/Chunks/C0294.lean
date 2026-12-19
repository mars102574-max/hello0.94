import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0294
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4911529984
theorem step0 : Link 4911529984 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4911529984 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4911529984 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4911529984 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4911529984 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4911529984 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4911529984 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4911529984 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4911529984 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2342 (select marks 7) ⟨5400280691611166290680,5400283543342001200212,24535433151827,24535446024358,Data.p0294,true⟩) 5402582775158602112481 5402585628140414635312 24535902524666 24535915401293 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2342 ⟨5400280691611166290680,5400283543342001200212,24535433151827,24535446024358,Data.p0294,true⟩) 5402582775158602112481 5402585628140414635312 24535902524666 24535915401293 = true :=
  finish (i:=2342) mask leaf

end Psi094.Range34.Chunks.C0294
