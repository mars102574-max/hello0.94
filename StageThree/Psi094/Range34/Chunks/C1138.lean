import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1138
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6681526272
theorem step0 : Link 6681526272 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6681526272 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6681526272 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6681526272 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6681526272 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6681526272 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6681526272 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6681526272 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6681526272 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3186 (select marks 7) ⟨7346438677483408923143,7346442712026682250207,24873817791018,24873834120573,Data.p1138,true⟩) 7348748936369443369437 7348752972461889509497 24874162841590 24874179175241 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3186 ⟨7346438677483408923143,7346442712026682250207,24873817791018,24873834120573,Data.p1138,true⟩) 7348748936369443369437 7348752972461889509497 24874162841590 24874179175241 = true :=
  finish (i:=3186) mask leaf

end Psi094.Range34.Chunks.C1138
