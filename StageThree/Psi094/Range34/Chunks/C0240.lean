import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0240
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4798283776
theorem step0 : Link 4798283776 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4798283776 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4798283776 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4798283776 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4798283776 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2288 (select marks 3) ⟨5275773819090721258875,5275776603518366017164,24509784766191,24509797417538,Data.p0240,true⟩) 5278077908480276759854 5278080694141523232699 24510265214520 24510277869963 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2288 ⟨5275773819090721258875,5275776603518366017164,24509784766191,24509797417538,Data.p0240,true⟩) 5278077908480276759854 5278080694141523232699 24510265214520 24510277869963 = true :=
  finish (i:=2288) mask leaf
end Psi094.Range34.Chunks.C0240
