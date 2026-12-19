import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0502
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5347737600
theorem step0 : Link 5347737600 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5347737600 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5347737600 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5347737600 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5347737600 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5347737600 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5347737600 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5347737600 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5347737600 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2550 (select marks 7) ⟨5879882683969005078450,5879885804088970066723,24628987986782,24629001711281,Data.p0502,true⟩) 5882193543594249670250 5882196665041706944400 24629419080812 24629432809407 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2550 ⟨5879882683969005078450,5879885804088970066723,24628987986782,24629001711281,Data.p0502,true⟩) 5882193543594249670250 5882196665041706944400 24629419080812 24629432809407 = true :=
  finish (i:=2550) mask leaf

end Psi094.Range34.Chunks.C0502
