import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0192
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4697620480
theorem step0 : Link 4697620480 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4697620480 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4697620480 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4697620480 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4697620480 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2240 (select marks 3) ⟨5165098951895781714856,5165101677468788912510,24486472810190,24486485264929,Data.p0192,true⟩) 5167407229133564628795 5167409955926001034080 24486963551608 24486976010443 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2240 ⟨5165098951895781714856,5165101677468788912510,24486472810190,24486485264929,Data.p0192,true⟩) 5167407229133564628795 5167409955926001034080 24486963551608 24486976010443 = true :=
  finish (i:=2240) mask leaf
end Psi094.Range34.Chunks.C0192
