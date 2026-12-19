import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0174
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4659871744
theorem step0 : Link 4659871744 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4659871744 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4659871744 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4659871744 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4659871744 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2222 (select marks 3) ⟨5123574639855308484951,5123577343549996955311,24477601802482,24477614183493,Data.p0174,true⟩) 5125879816803559619586 5125882521709907936912 24478096518433 24478108903540 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2222 ⟨5123574639855308484951,5123577343549996955311,24477601802482,24477614183493,Data.p0174,true⟩) 5125879816803559619586 5125882521709907936912 24478096518433 24478108903540 = true :=
  finish (i:=2222) mask leaf
end Psi094.Range34.Chunks.C0174
