import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0140
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4588568576
theorem step0 : Link 4588568576 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4588568576 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4588568576 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4588568576 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4588568576 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2188 (select marks 3) ⟨5045178914323692424859,5045181576886922974045,24460647629044,24460659870791,Data.p0140,true⟩) 5047481736704108429190 5047484400466183833097 24461150030821 24461162276664 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2188 ⟨5045178914323692424859,5045181576886922974045,24460647629044,24460659870791,Data.p0140,true⟩) 5047481736704108429190 5047484400466183833097 24461150030821 24461162276664 = true :=
  finish (i:=2188) mask leaf
end Psi094.Range34.Chunks.C0140
