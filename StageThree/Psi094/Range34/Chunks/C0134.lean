import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0134
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4575985664
theorem step0 : Link 4575985664 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4575985664 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4575985664 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4575985664 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4575985664 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2182 (select marks 3) ⟨5031355000094554750786,5031357655468183080576,24457628387934,24457640605105,Data.p0134,true⟩) 5033654273137751230704 5033656929706346492199 24458132170893 24458144392160 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2182 ⟨5031355000094554750786,5031357655468183080576,24457628387934,24457640605105,Data.p0134,true⟩) 5033654273137751230704 5033656929706346492199 24458132170893 24458144392160 = true :=
  finish (i:=2182) mask leaf
end Psi094.Range34.Chunks.C0134
