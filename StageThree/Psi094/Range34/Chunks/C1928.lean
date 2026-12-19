import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1928
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8338276352
theorem step0 : Link 8338276352 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8338276352 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8338276352 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8338276352 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8338276352 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8338276352 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8338276352 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8338276352 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8338276352 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8338276352 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8338276352 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3976 (select marks 9) ⟨9168042629007578464387,9168047999277753901357,25117368707819,25117388273214,Data.p1928,true⟩) 9170347964012789402556 9170353336103686899176 25117645207654 25117664777145 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3976 ⟨9168042629007578464387,9168047999277753901357,25117368707819,25117388273214,Data.p1928,true⟩) 9170347964012789402556 9170353336103686899176 25117645207654 25117664777145 = true :=
  finish (i:=3976) mask leaf

end Psi094.Range34.Chunks.C1928
