import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1608
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7667187712
theorem step0 : Link 7667187712 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7667187712 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7667187712 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7667187712 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7667187712 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7667187712 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7667187712 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7667187712 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7667187712 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7667187712 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7667187712 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3656 (select marks 9) ⟨8430115716279516805287,8430120517821160864678,25025113194100,25025131448775,Data.p1608,true⟩) 8432425172718705214464 8432429975972270751377 25025413892145 25025432150916 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3656 ⟨8430115716279516805287,8430120517821160864678,25025113194100,25025131448775,Data.p1608,true⟩) 8432425172718705214464 8432429975972270751377 25025413892145 25025432150916 = true :=
  finish (i:=3656) mask leaf

end Psi094.Range34.Chunks.C1608
