import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1139
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6683623424
theorem step0 : Link 6683623424 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6683623424 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6683623424 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6683623424 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6683623424 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6683623424 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6683623424 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6683623424 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6683623424 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3187 (select marks 7) ⟨7348748936369443369437,7348752972461889509497,24874162841590,24874179175241,Data.p1139,true⟩) 7351060222271994504059 7351064259914654024927 24874507783909 24874524121656 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3187 ⟨7348748936369443369437,7348752972461889509497,24874162841590,24874179175241,Data.p1139,true⟩) 7351060222271994504059 7351064259914654024927 24874507783909 24874524121656 = true :=
  finish (i:=3187) mask leaf

end Psi094.Range34.Chunks.C1139
