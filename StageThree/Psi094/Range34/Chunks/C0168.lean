import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0168
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4647288832
theorem step0 : Link 4647288832 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4647288832 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4647288832 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4647288832 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4647288832 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2216 (select marks 3) ⟨5109744169911195344477,5109746866300165090084,24474628823141,24474641179576,Data.p0168,true⟩) 5112050984128916786660 5112053681771626062977 24475124878281 24475137238812 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2216 ⟨5109744169911195344477,5109746866300165090084,24474628823141,24474641179576,Data.p0168,true⟩) 5112050984128916786660 5112053681771626062977 24475124878281 24475137238812 = true :=
  finish (i:=2216) mask leaf
end Psi094.Range34.Chunks.C0168
