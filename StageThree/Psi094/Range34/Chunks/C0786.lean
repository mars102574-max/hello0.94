import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0786
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5943328768
theorem step0 : Link 5943328768 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5943328768 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5943328768 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5943328768 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5943328768 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5943328768 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5943328768 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5943328768 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5943328768 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2834 (select marks 7) ⟨6534753857578287437501,6534757368473908491163,24745091071065,24745105958828,Data.p0786,true⟩) 6537055738230760029736 6537059250547231469894 24745478971783 24745493863642 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2834 ⟨6534753857578287437501,6534757368473908491163,24745091071065,24745105958828,Data.p0786,true⟩) 6537055738230760029736 6537059250547231469894 24745478971783 24745493863642 = true :=
  finish (i:=2834) mask leaf

end Psi094.Range34.Chunks.C0786
