import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0045
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4389339136
theorem step0 : Link 4389339136 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4389339136 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4389339136 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4389339136 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4389339136 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2093 (select marks 3) ⟨4826136346369676995231,4826138896408566505477,24411841154478,24411853007105,Data.p0045,true⟩) 4828448221384912539260 4828450772595035364229 24412366354642 24412378211365 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2093 ⟨4826136346369676995231,4826138896408566505477,24411841154478,24411853007105,Data.p0045,true⟩) 4828448221384912539260 4828450772595035364229 24412366354642 24412378211365 = true :=
  finish (i:=2093) mask leaf
end Psi094.Range34.Chunks.C0045
