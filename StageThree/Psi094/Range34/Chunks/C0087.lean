import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0087
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4477419520
theorem step0 : Link 4477419520 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4477419520 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4477419520 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4477419520 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4477419520 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2135 (select marks 3) ⟨4922955320286311223601,4922957919666564970800,24433686372476,24433698397135,Data.p0087,true⟩) 4925261615796930673738 4925264216359820228659 24434201243200 24434213271955 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2135 ⟨4922955320286311223601,4922957919666564970800,24433686372476,24433698397135,Data.p0087,true⟩) 4925261615796930673738 4925264216359820228659 24434201243200 24434213271955 = true :=
  finish (i:=2135) mask leaf
end Psi094.Range34.Chunks.C0087
