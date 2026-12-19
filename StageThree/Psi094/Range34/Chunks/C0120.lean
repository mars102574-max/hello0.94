import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0120
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4546625536
theorem step0 : Link 4546625536 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4546625536 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4546625536 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4546625536 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4546625536 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2168 (select marks 3) ⟨4999063446496762224365,4999066085083619050661,24450551081536,24450563241363,Data.p0120,true⟩) 5001371455735986857498 5001374095517579075357 24451058116972 24451070280895 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2168 ⟨4999063446496762224365,4999066085083619050661,24450551081536,24450563241363,Data.p0120,true⟩) 5001371455735986857498 5001374095517579075357 24451058116972 24451070280895 = true :=
  finish (i:=2168) mask leaf
end Psi094.Range34.Chunks.C0120
