import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0357
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5043650560
theorem step0 : Link 5043650560 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5043650560 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5043650560 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5043650560 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5043650560 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5043650560 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5043650560 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5043650560 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5043650560 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2405 (select marks 7) ⟨5545544180247333397919,5545547111640783271869,24564619135095,24564632265674,Data.p0357,true⟩) 5547846164371776981474 5547849097037727965500 24565076214999 24565089349674 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2405 ⟨5545544180247333397919,5545547111640783271869,24564619135095,24564632265674,Data.p0357,true⟩) 5547846164371776981474 5547849097037727965500 24565076214999 24565089349674 = true :=
  finish (i:=2405) mask leaf

end Psi094.Range34.Chunks.C0357
