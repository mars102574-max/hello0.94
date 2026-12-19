import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0119
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4544528384
theorem step0 : Link 4544528384 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4544528384 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4544528384 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4544528384 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4544528384 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2167 (select marks 3) ⟨4996764018276853339180,4996766655673755755000,24450043812173,24450055967904,Data.p0119,true⟩) 4999063446496762224365 4999066085083619050661 24450551081536 24450563241363 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2167 ⟨4996764018276853339180,4996766655673755755000,24450043812173,24450055967904,Data.p0119,true⟩) 4999063446496762224365 4999066085083619050661 24450551081536 24450563241363 = true :=
  finish (i:=2167) mask leaf
end Psi094.Range34.Chunks.C0119
