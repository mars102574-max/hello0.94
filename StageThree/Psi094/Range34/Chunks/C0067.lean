import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0067
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4435476480
theorem step0 : Link 4435476480 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4435476480 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4435476480 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4435476480 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4435476480 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2115 (select marks 3) ⟨4876868401814559936405,4876870977633209774496,24423338000161,24423349942900,Data.p0067,true⟩) 4879173342186663092458 4879175919180478054247 24423857738515 24423869685350 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2115 ⟨4876868401814559936405,4876870977633209774496,24423338000161,24423349942900,Data.p0067,true⟩) 4879173342186663092458 4879175919180478054247 24423857738515 24423869685350 = true :=
  finish (i:=2115) mask leaf
end Psi094.Range34.Chunks.C0067
