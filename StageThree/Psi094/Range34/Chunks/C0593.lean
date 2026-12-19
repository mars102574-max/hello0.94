import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0593
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5538578432
theorem step0 : Link 5538578432 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5538578432 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5538578432 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5538578432 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5538578432 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5538578432 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5538578432 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5538578432 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5538578432 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2641 (select marks 7) ⟨6089694788475032310722,6089698030679196677689,24667541338237,24667555435472,Data.p0593,true⟩) 6092006797902311731320 6092010041466043699663 24667957580934 24667971682265 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2641 ⟨6089694788475032310722,6089698030679196677689,24667541338237,24667555435472,Data.p0593,true⟩) 6092006797902311731320 6092010041466043699663 24667957580934 24667971682265 = true :=
  finish (i:=2641) mask leaf

end Psi094.Range34.Chunks.C0593
