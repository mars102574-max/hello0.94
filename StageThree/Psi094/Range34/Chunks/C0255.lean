import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0255
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4829741056
theorem step0 : Link 4829741056 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4829741056 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4829741056 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4829741056 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4829741056 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2303 (select marks 3) ⟨5310357589923379932913,5310360392902887088534,24516969540061,24516982252848,Data.p0255,true⟩) 5312664095343345578963 5312666899562873332668 24517446859783 24517459576666 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2303 ⟨5310357589923379932913,5310360392902887088534,24516969540061,24516982252848,Data.p0255,true⟩) 5312664095343345578963 5312666899562873332668 24517446859783 24517459576666 = true :=
  finish (i:=2303) mask leaf
end Psi094.Range34.Chunks.C0255
