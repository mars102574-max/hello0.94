import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0114
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4534042624
theorem step0 : Link 4534042624 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4534042624 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4534042624 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4534042624 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4534042624 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2162 (select marks 3) ⟨4985224246129169783125,4985226877559332926969,24447503948876,24447516084127,Data.p0114,true⟩) 4987532175540094278376 4987534808162903324986 24448012391122 24448024530469 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2162 ⟨4985224246129169783125,4985226877559332926969,24447503948876,24447516084127,Data.p0114,true⟩) 4987532175540094278376 4987534808162903324986 24448012391122 24448024530469 = true :=
  finish (i:=2162) mask leaf
end Psi094.Range34.Chunks.C0114
