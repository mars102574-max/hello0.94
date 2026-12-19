import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0040
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4378853376
theorem step0 : Link 4378853376 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4378853376 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4378853376 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4378853376 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4378853376 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2088 (select marks 3) ⟨4814613776797185277195,4814616320968367001520,24409211383956,24409223216103,Data.p0040,true⟩) 4816920960283277180646 4816923505621609127327 24409737841489 24409749677732 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2088 ⟨4814613776797185277195,4814616320968367001520,24409211383956,24409223216103,Data.p0040,true⟩) 4816920960283277180646 4816923505621609127327 24409737841489 24409749677732 = true :=
  finish (i:=2088) mask leaf
end Psi094.Range34.Chunks.C0040
