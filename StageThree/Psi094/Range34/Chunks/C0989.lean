import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0989
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6369050624
theorem step0 : Link 6369050624 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6369050624 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6369050624 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6369050624 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6369050624 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6369050624 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6369050624 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6369050624 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6369050624 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3037 (select marks 7) ⟨7002857897302699677515,7002861704579304301340,24821155927206,24821171646457,Data.p0989,true⟩) 7005170761871895987054 7005174570648191507254 24821517903847 24821533627194 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3037 ⟨7002857897302699677515,7002861704579304301340,24821155927206,24821171646457,Data.p0989,true⟩) 7005170761871895987054 7005174570648191507254 24821517903847 24821533627194 = true :=
  finish (i:=3037) mask leaf

end Psi094.Range34.Chunks.C0989
