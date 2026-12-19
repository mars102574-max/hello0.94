import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1046
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6488588288
theorem step0 : Link 6488588288 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6488588288 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6488588288 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6488588288 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6488588288 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6488588288 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6488588288 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6488588288 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6488588288 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3094 (select marks 7) ⟨7134250800475028991642,7134254693567955411378,24841600726261,24841616678984,Data.p1046,true⟩) 7136553720233104570376 7136557614838010820612 24841956035322 24841971992141 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3094 ⟨7134250800475028991642,7134254693567955411378,24841600726261,24841616678984,Data.p1046,true⟩) 7136553720233104570376 7136557614838010820612 24841956035322 24841971992141 = true :=
  finish (i:=3094) mask leaf

end Psi094.Range34.Chunks.C1046
