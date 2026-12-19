import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0088
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4479516672
theorem step0 : Link 4479516672 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4479516672 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4479516672 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4479516672 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4479516672 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2136 (select marks 3) ⟨4925261615796930673738,4925264216359820228659,24434201243200,24434213271955,Data.p0088,true⟩) 4927571893819668608637 4927574495567576081157 24434715872936 24434727905787 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2136 ⟨4925261615796930673738,4925264216359820228659,24434201243200,24434213271955,Data.p0088,true⟩) 4927571893819668608637 4927574495567576081157 24434715872936 24434727905787 = true :=
  finish (i:=2136) mask leaf
end Psi094.Range34.Chunks.C0088
