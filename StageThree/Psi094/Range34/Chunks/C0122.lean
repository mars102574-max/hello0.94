import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0122
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4550819840
theorem step0 : Link 4550819840 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4550819840 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4550819840 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4550819840 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4550819840 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2170 (select marks 3) ⟨5003665510296804064701,5003668151306379512714,24451564918697,24451577086716,Data.p0122,true⟩) 5005979019029160906283 5005981661237012857202 24452071486924 24452083659039 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2170 ⟨5003665510296804064701,5003668151306379512714,24451564918697,24451577086716,Data.p0122,true⟩) 5005979019029160906283 5005981661237012857202 24452071486924 24452083659039 = true :=
  finish (i:=2170) mask leaf
end Psi094.Range34.Chunks.C0122
