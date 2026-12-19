import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0811
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5995757568
theorem step0 : Link 5995757568 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5995757568 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5995757568 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5995757568 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5995757568 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5995757568 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5995757568 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5995757568 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5995757568 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2859 (select marks 7) ⟨6592410816715421875318,6592414363300129343075,24754747768728,24754762758891,Data.p0811,true⟩) 6594720502106334329454 6594724050124879845659 24755132278084 24755147272343 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2859 ⟨6592410816715421875318,6592414363300129343075,24754747768728,24754762758891,Data.p0811,true⟩) 6594720502106334329454 6594724050124879845659 24755132278084 24755147272343 = true :=
  finish (i:=2859) mask leaf

end Psi094.Range34.Chunks.C0811
