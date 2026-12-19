import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0162
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4634705920
theorem step0 : Link 4634705920 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4634705920 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4634705920 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4634705920 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4634705920 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2210 (select marks 3) ⟨5095913664915478348901,5095916354054245881614,24471647783248,24471660115107,Data.p0162,true⟩) 5098221450376984943520 5098224140724684762345 24472145184848 24472157520803 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2210 ⟨5095913664915478348901,5095916354054245881614,24471647783248,24471660115107,Data.p0162,true⟩) 5098221450376984943520 5098224140724684762345 24472145184848 24472157520803 = true :=
  finish (i:=2210) mask leaf
end Psi094.Range34.Chunks.C0162
