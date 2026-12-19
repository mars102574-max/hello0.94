import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0180
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4672454656
theorem step0 : Link 4672454656 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4672454656 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4672454656 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4672454656 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4672454656 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2228 (select marks 3) ⟨5137407831901149932691,5137410542872002942521,24480566764743,24480579170330,Data.p0180,true⟩) 5139717155981760452583 5139719868168501798893 24481060148715 24481072558398 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2228 ⟨5137407831901149932691,5137410542872002942521,24480566764743,24480579170330,Data.p0180,true⟩) 5139717155981760452583 5139719868168501798893 24481060148715 24481072558398 = true :=
  finish (i:=2228) mask leaf
end Psi094.Range34.Chunks.C0180
