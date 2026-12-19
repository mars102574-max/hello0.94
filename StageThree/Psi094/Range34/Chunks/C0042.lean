import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0042
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4383047680
theorem step0 : Link 4383047680 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4383047680 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4383047680 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4383047680 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4383047680 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2090 (select marks 3) ⟨4819226594693868535842,4819229141198911929325,24410264047068,24410275887407,Data.p0042,true⟩) 4821535537627411371482 4821538085301185777240 24410790000930 24410801845365 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2090 ⟨4819226594693868535842,4819229141198911929325,24410264047068,24410275887407,Data.p0042,true⟩) 4821535537627411371482 4821538085301185777240 24410790000930 24410801845365 = true :=
  finish (i:=2090) mask leaf
end Psi094.Range34.Chunks.C0042
