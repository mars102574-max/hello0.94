import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0091
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4485808128
theorem step0 : Link 4485808128 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4485808128 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4485808128 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4485808128 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4485808128 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2139 (select marks 3) ⟨4932173927153660367183,4932176531263118062565,24435744410340,24435756451383,Data.p0091,true⟩) 4934483483571562357223 4934486088866694042512 24436258318461 24436270363600 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2139 ⟨4932173927153660367183,4932176531263118062565,24435744410340,24435756451383,Data.p0091,true⟩) 4934483483571562357223 4934486088866694042512 24436258318461 24436270363600 = true :=
  finish (i:=2139) mask leaf
end Psi094.Range34.Chunks.C0091
