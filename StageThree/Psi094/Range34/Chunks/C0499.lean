import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0499
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5341446144
theorem step0 : Link 5341446144 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5341446144 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5341446144 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5341446144 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5341446144 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5341446144 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5341446144 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5341446144 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5341446144 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2547 (select marks 7) ⟨5872968240445301822085,5872971356595405734366,24627693689624,24627707401835,Data.p0499,true⟩) 5875276872957076778990 5875279990432313988579 24628125291324 24628139007631 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2547 ⟨5872968240445301822085,5872971356595405734366,24627693689624,24627707401835,Data.p0499,true⟩) 5875276872957076778990 5875279990432313988579 24628125291324 24628139007631 = true :=
  finish (i:=2547) mask leaf

end Psi094.Range34.Chunks.C0499
