import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0166
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4643094528
theorem step0 : Link 4643094528 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4643094528 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4643094528 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4643094528 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4643094528 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2214 (select marks 3) ⟨5105134149040269742034,5105136843011228897905,24473636040950,24473648389193,Data.p0166,true⟩) 5107447518469458547323 5107450213653636940178 24474132544096 24474144896435 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2214 ⟨5105134149040269742034,5105136843011228897905,24473636040950,24473648389193,Data.p0166,true⟩) 5107447518469458547323 5107450213653636940178 24474132544096 24474144896435 = true :=
  finish (i:=2214) mask leaf
end Psi094.Range34.Chunks.C0166
