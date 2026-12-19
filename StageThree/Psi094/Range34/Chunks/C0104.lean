import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0104
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4513071104
theorem step0 : Link 4513071104 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4513071104 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4513071104 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4513071104 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4513071104 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2152 (select marks 3) ⟨4962167640531658546642,4962170260065673600303,24442406552840,24442418647131,Data.p0104,true⟩) 4964470444785242884501 4964473065505862042096 24442917357201 24442929455588 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2152 ⟨4962167640531658546642,4962170260065673600303,24442406552840,24442418647131,Data.p0104,true⟩) 4964470444785242884501 4964473065505862042096 24442917357201 24442929455588 = true :=
  finish (i:=2152) mask leaf
end Psi094.Range34.Chunks.C0104
