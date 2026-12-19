import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0028
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4353687552
theorem step0 : Link 4353687552 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4353687552 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4353687552 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4353687552 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4353687552 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2076 (select marks 3) ⟨4786924454561156517837,4786926984751333274236,24402874152845,24402885935840,Data.p0028,true⟩) 4789237554825027658068 4789240086181274265767 24403403652766 24403415439857 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2076 ⟨4786924454561156517837,4786926984751333274236,24402874152845,24402885935840,Data.p0028,true⟩) 4789237554825027658068 4789240086181274265767 24403403652766 24403415439857 = true :=
  finish (i:=2076) mask leaf
end Psi094.Range34.Chunks.C0028
