import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0190
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4693426176
theorem step0 : Link 4693426176 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4693426176 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4693426176 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4693426176 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4693426176 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2238 (select marks 3) ⟨5160484287069604945193,5160487010205781896457,24485490669761,24485503116308,Data.p0190,true⟩) 5162794161269878085561 5162796885625644465056 24485981849639 24485994300282 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2238 ⟨5160484287069604945193,5160487010205781896457,24485490669761,24485503116308,Data.p0190,true⟩) 5162794161269878085561 5162796885625644465056 24485981849639 24485994300282 = true :=
  finish (i:=2238) mask leaf
end Psi094.Range34.Chunks.C0190
