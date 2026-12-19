import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0135
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4578082816
theorem step0 : Link 4578082816 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4578082816 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4578082816 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4578082816 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4578082816 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2183 (select marks 3) ⟨5033654273137751230704,5033656929706346492199,24458132170893,24458144392160,Data.p0135,true⟩) 5035956296193920355263 5035958953959257593629 24458635723127 24458647948490 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2183 ⟨5033654273137751230704,5033656929706346492199,24458132170893,24458144392160,Data.p0135,true⟩) 5035956296193920355263 5035958953959257593629 24458635723127 24458647948490 = true :=
  finish (i:=2183) mask leaf
end Psi094.Range34.Chunks.C0135
