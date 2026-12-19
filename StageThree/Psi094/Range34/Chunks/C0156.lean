import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0156
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4622123008
theorem step0 : Link 4622123008 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4622123008 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4622123008 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4622123008 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4622123008 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2204 (select marks 3) ⟨5082071123741315355167,5082073805593109931951,24468658638989,24468670946272,Data.p0156,true⟩) 5084382554684923295471 5084385237745505469042 24469157394372 24469169705751 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2204 ⟨5082071123741315355167,5082073805593109931951,24468658638989,24468670946272,Data.p0156,true⟩) 5084382554684923295471 5084385237745505469042 24469157394372 24469169705751 = true :=
  finish (i:=2204) mask leaf
end Psi094.Range34.Chunks.C0156
