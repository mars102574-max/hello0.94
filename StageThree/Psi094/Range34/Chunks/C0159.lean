import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0159
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4628414464
theorem step0 : Link 4628414464 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4628414464 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4628414464 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4628414464 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4628414464 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2207 (select marks 3) ⟨5088994142557094434900,5088996828030393738606,24470154226919,24470166546490,Data.p0159,true⟩) 5091304650257996706859 5091307336940630388163 24470652304489 24470664628156 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2207 ⟨5088994142557094434900,5088996828030393738606,24470154226919,24470166546490,Data.p0159,true⟩) 5091304650257996706859 5091307336940630388163 24470652304489 24470664628156 = true :=
  finish (i:=2207) mask leaf
end Psi094.Range34.Chunks.C0159
