import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0041
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4380950528
theorem step0 : Link 4380950528 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4380950528 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4380950528 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4380950528 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4380950528 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2089 (select marks 3) ⟨4816920960283277180646,4816923505621609127327,24409737841489,24409749677732,Data.p0041,true⟩) 4819226594693868535842 4819229141198911929325 24410264047068 24410275887407 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2089 ⟨4816920960283277180646,4816923505621609127327,24409737841489,24409749677732,Data.p0041,true⟩) 4819226594693868535842 4819229141198911929325 24410264047068 24410275887407 = true :=
  finish (i:=2089) mask leaf
end Psi094.Range34.Chunks.C0041
