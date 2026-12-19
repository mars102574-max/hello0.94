import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0254
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4827643904
theorem step0 : Link 4827643904 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4827643904 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4827643904 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4827643904 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4827643904 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2302 (select marks 3) ⟨5308052379828870243927,5308055181569395638887,24516492013033,24516504721724,Data.p0254,true⟩) 5310357589923379932913 5310360392902887088534 24516969540061 24516982252848 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2302 ⟨5308052379828870243927,5308055181569395638887,24516492013033,24516504721724,Data.p0254,true⟩) 5310357589923379932913 5310360392902887088534 24516969540061 24516982252848 = true :=
  finish (i:=2302) mask leaf
end Psi094.Range34.Chunks.C0254
