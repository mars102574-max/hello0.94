import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0232
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4781506560
theorem step0 : Link 4781506560 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4781506560 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4781506560 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4781506560 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4781506560 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2280 (select marks 3) ⟨5257318855759448976883,5257321630318740255395,24505933602832,24505946221411,Data.p0232,true⟩) 5259636000327561737921 5259638776124684682320 24506415736590 24506428359265 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2280 ⟨5257318855759448976883,5257321630318740255395,24505933602832,24505946221411,Data.p0232,true⟩) 5259636000327561737921 5259638776124684682320 24506415736590 24506428359265 = true :=
  finish (i:=2280) mask leaf
end Psi094.Range34.Chunks.C0232
