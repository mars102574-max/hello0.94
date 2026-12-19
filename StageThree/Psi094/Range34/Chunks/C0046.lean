import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0046
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4391436288
theorem step0 : Link 4391436288 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4391436288 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4391436288 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4391436288 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4391436288 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2094 (select marks 3) ⟨4828448221384912539260,4828450772595035364229,24412366354642,24412378211365,Data.p0046,true⟩) 4830749465624237279949 4830752018000539624207 24412891304052 24412903164871 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2094 ⟨4828448221384912539260,4828450772595035364229,24412366354642,24412378211365,Data.p0046,true⟩) 4830749465624237279949 4830752018000539624207 24412891304052 24412903164871 = true :=
  finish (i:=2094) mask leaf
end Psi094.Range34.Chunks.C0046
