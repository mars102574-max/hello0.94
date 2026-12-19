import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1626
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7704936448
theorem step0 : Link 7704936448 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7704936448 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7704936448 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7704936448 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7704936448 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7704936448 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7704936448 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7704936448 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7704936448 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7704936448 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7704936448 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3674 (select marks 9) ⟨8471605784139197568126,8471610616770703787428,25030513216695,25030531545098,Data.p1626,true⟩) 8473911959211939221617 8473916793559226005524 25030812441725 25030830774224 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3674 ⟨8471605784139197568126,8471610616770703787428,25030513216695,25030531545098,Data.p1626,true⟩) 8473911959211939221617 8473916793559226005524 25030812441725 25030830774224 = true :=
  finish (i:=3674) mask leaf

end Psi094.Range34.Chunks.C1626
