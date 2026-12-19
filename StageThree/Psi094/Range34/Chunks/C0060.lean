import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0060
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4420796416
theorem step0 : Link 4420796416 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4420796416 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4420796416 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4420796416 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4420796416 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2108 (select marks 3) ⟨4860727122415056416741,4860729690013655315254,24419692936282,24419704850349,Data.p0060,true⟩) 4863027775093096747952 4863030343862301357211 24420214400122 24420226318285 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2108 ⟨4860727122415056416741,4860729690013655315254,24419692936282,24419704850349,Data.p0060,true⟩) 4863027775093096747952 4863030343862301357211 24420214400122 24420226318285 = true :=
  finish (i:=2108) mask leaf
end Psi094.Range34.Chunks.C0060
