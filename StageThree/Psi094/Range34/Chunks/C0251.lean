import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0251
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4821352448
theorem step0 : Link 4821352448 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4821352448 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4821352448 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4821352448 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4821352448 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2299 (select marks 3) ⟨5301139519563449114139,5301142317590568466310,24515058186304,24515070882707,Data.p0251,true⟩) 5303440880819613061775 5303443680082624323183 24515536336333 24515549036832 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2299 ⟨5301139519563449114139,5301142317590568466310,24515058186304,24515070882707,Data.p0251,true⟩) 5303440880819613061775 5303443680082624323183 24515536336333 24515549036832 = true :=
  finish (i:=2299) mask leaf
end Psi094.Range34.Chunks.C0251
