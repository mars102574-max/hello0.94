import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0066
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4433379328
theorem step0 : Link 4433379328 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4433379328 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4433379328 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4433379328 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4433379328 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2114 (select marks 3) ⟨4874564817106161583597,4874567391750682160086,24422818016011,24422829954654,Data.p0066,true⟩) 4876868401814559936405 4876870977633209774496 24423338000161 24423349942900 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2114 ⟨4874564817106161583597,4874567391750682160086,24422818016011,24422829954654,Data.p0066,true⟩) 4876868401814559936405 4876870977633209774496 24423338000161 24423349942900 = true :=
  finish (i:=2114) mask leaf
end Psi094.Range34.Chunks.C0066
