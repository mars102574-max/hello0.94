import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0165
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4640997376
theorem step0 : Link 4640997376 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4640997376 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4640997376 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4640997376 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4640997376 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2213 (select marks 3) ⟨5102823885726712628791,5102826578486411468404,24473139313495,24473151657642,Data.p0165,true⟩) 5105134149040269742034 5105136843011228897905 24473636040950 24473648389193 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2213 ⟨5102823885726712628791,5102826578486411468404,24473139313495,24473151657642,Data.p0165,true⟩) 5105134149040269742034 5105136843011228897905 24473636040950 24473648389193 = true :=
  finish (i:=2213) mask leaf
end Psi094.Range34.Chunks.C0165
