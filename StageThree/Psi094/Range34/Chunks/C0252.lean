import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0252
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4823449600
theorem step0 : Link 4823449600 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4823449600 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4823449600 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4823449600 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4823449600 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2300 (select marks 3) ⟨5303440880819613061775,5303443680082624323183,24515536336333,24515549036832,Data.p0252,true⟩) 5305744481091212896851 5305747281591657009299 24516014278515 24516026983110 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2300 ⟨5303440880819613061775,5303443680082624323183,24515536336333,24515549036832,Data.p0252,true⟩) 5305744481091212896851 5305747281591657009299 24516014278515 24516026983110 = true :=
  finish (i:=2300) mask leaf
end Psi094.Range34.Chunks.C0252
