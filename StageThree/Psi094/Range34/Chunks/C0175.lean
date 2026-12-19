import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0175
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4661968896
theorem step0 : Link 4661968896 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4661968896 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4661968896 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4661968896 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4661968896 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2223 (select marks 3) ⟨5125879816803559619586,5125882521709907936912,24478096518433,24478108903540,Data.p0175,true⟩) 5128185407487870112976 5128188113606425282195 24478591011886 24478603401089 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2223 ⟨5125879816803559619586,5125882521709907936912,24478096518433,24478108903540,Data.p0175,true⟩) 5128185407487870112976 5128188113606425282195 24478591011886 24478603401089 = true :=
  finish (i:=2223) mask leaf
end Psi094.Range34.Chunks.C0175
