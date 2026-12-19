import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0155
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4620025856
theorem step0 : Link 4620025856 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4620025856 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4620025856 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4620025856 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4620025856 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2203 (select marks 3) ⟨5079765379963018037666,5079768060609334447739,24468159657256,24468171960443,Data.p0155,true⟩) 5082071123741315355167 5082073805593109931951 24468658638989 24468670946272 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2203 ⟨5079765379963018037666,5079768060609334447739,24468159657256,24468171960443,Data.p0155,true⟩) 5082071123741315355167 5082073805593109931951 24468658638989 24468670946272 = true :=
  finish (i:=2203) mask leaf
end Psi094.Range34.Chunks.C0155
