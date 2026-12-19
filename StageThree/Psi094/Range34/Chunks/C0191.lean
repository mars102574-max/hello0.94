import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0191
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4695523328
theorem step0 : Link 4695523328 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4695523328 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4695523328 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4695523328 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4695523328 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2239 (select marks 3) ⟨5162794161269878085561,5162796885625644465056,24485981849639,24485994300282,Data.p0191,true⟩) 5165098951895781714856 5165101677468788912510 24486472810190 24486485264929 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2239 ⟨5162794161269878085561,5162796885625644465056,24485981849639,24485994300282,Data.p0191,true⟩) 5165098951895781714856 5165101677468788912510 24486472810190 24486485264929 = true :=
  finish (i:=2239) mask leaf
end Psi094.Range34.Chunks.C0191
