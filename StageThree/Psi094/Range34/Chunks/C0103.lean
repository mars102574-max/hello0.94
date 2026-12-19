import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0103
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4510973952
theorem step0 : Link 4510973952 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4510973952 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4510973952 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4510973952 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4510973952 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2151 (select marks 3) ⟨4959859898214801657000,4959862516559995659831,24441895511059,24441907601254,Data.p0103,true⟩) 4962167640531658546642 4962170260065673600303 24442406552840 24442418647131 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2151 ⟨4959859898214801657000,4959862516559995659831,24441895511059,24441907601254,Data.p0103,true⟩) 4962167640531658546642 4962170260065673600303 24442406552840 24442418647131 = true :=
  finish (i:=2151) mask leaf
end Psi094.Range34.Chunks.C0103
