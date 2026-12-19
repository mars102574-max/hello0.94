import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0193
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4699717632
theorem step0 : Link 4699717632 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4699717632 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4699717632 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4699717632 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4699717632 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2241 (select marks 3) ⟨5167407229133564628795,5167409955926001034080,24486963551608,24486976010443,Data.p0193,true⟩) 5169709993963173513841 5169712721972467273933 24487454074092 24487466537023 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2241 ⟨5167407229133564628795,5167409955926001034080,24486963551608,24486976010443,Data.p0193,true⟩) 5169709993963173513841 5169712721972467273933 24487454074092 24487466537023 = true :=
  finish (i:=2241) mask leaf
end Psi094.Range34.Chunks.C0193
