import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0179
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4670357504
theorem step0 : Link 4670357504 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4670357504 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4670357504 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4670357504 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4670357504 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2227 (select marks 3) ⟨5135100084366815347959,5135102794122956652020,24480073159274,24480085560765,Data.p0179,true⟩) 5137407831901149932691 5137410542872002942521 24480566764743 24480579170330 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2227 ⟨5135100084366815347959,5135102794122956652020,24480073159274,24480085560765,Data.p0179,true⟩) 5137407831901149932691 5137410542872002942521 24480566764743 24480579170330 = true :=
  finish (i:=2227) mask leaf
end Psi094.Range34.Chunks.C0179
