import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0235
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4787798016
theorem step0 : Link 4787798016 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4787798016 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4787798016 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4787798016 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4787798016 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2283 (select marks 3) ⟨5264240974977271521194,5264243753235434241091,24507379370325,24507392001192,Data.p0235,true⟩) 5266550230005498566474 5266553009498309572467 24507860870670 24507873505633 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2283 ⟨5264240974977271521194,5264243753235434241091,24507379370325,24507392001192,Data.p0235,true⟩) 5266550230005498566474 5266553009498309572467 24507860870670 24507873505633 = true :=
  finish (i:=2283) mask leaf
end Psi094.Range34.Chunks.C0235
