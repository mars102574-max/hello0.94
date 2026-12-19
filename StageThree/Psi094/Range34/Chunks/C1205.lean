import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1205
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6822035456
theorem step0 : Link 6822035456 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6822035456 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6822035456 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6822035456 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6822035456 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6822035456 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6822035456 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6822035456 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6822035456 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3253 (select marks 7) ⟨7500929359705820292670,7500933498776729360121,24896700038857,24896716642844,Data.p1205,true⟩) 7503233427966935744887 7503237568606439150063 24897037983678 24897054591761 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3253 ⟨7500929359705820292670,7500933498776729360121,24896700038857,24896716642844,Data.p1205,true⟩) 7503233427966935744887 7503237568606439150063 24897037983678 24897054591761 = true :=
  finish (i:=3253) mask leaf

end Psi094.Range34.Chunks.C1205
