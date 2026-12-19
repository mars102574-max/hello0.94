import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0637
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5630853120
theorem step0 : Link 5630853120 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5630853120 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5630853120 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5630853120 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5630853120 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5630853120 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5630853120 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5630853120 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5630853120 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2685 (select marks 7) ⟨6191193484683141489097,6191196786992751803434,24685708563610,24685722841069,Data.p0637,true⟩) 6193491903668050888066 6193495207344517257750 24686117986423 24686132267978 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2685 ⟨6191193484683141489097,6191196786992751803434,24685708563610,24685722841069,Data.p0637,true⟩) 6193491903668050888066 6193495207344517257750 24686117986423 24686132267978 = true :=
  finish (i:=2685) mask leaf

end Psi094.Range34.Chunks.C0637
