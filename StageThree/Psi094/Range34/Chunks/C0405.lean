import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0405
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5144313856
theorem step0 : Link 5144313856 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5144313856 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5144313856 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5144313856 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5144313856 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5144313856 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5144313856 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5144313856 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5144313856 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2453 (select marks 7) ⟨5656219365972822503452,5656222359052375415152,24586347413333,24586360740520,Data.p0405,true⟩) 5658522340912835070098 5658525335281903127042 24586795550923 24586808882206 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2453 ⟨5656219365972822503452,5656222359052375415152,24586347413333,24586360740520,Data.p0405,true⟩) 5658522340912835070098 5658525335281903127042 24586795550923 24586808882206 = true :=
  finish (i:=2453) mask leaf

end Psi094.Range34.Chunks.C0405
