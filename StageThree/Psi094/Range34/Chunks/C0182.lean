import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0182
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4676648960
theorem step0 : Link 4676648960 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4676648960 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4676648960 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4676648960 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4676648960 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2230 (select marks 3) ⟨5142027885316080206590,5142030598719786060712,24481553311389,24481565725168,Data.p0182,true⟩) 5144331108520695963057 5144333823137748082672 24482046252960 24482058670835 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2230 ⟨5142027885316080206590,5142030598719786060712,24481553311389,24481565725168,Data.p0182,true⟩) 5144331108520695963057 5144333823137748082672 24482046252960 24482058670835 = true :=
  finish (i:=2230) mask leaf
end Psi094.Range34.Chunks.C0182
