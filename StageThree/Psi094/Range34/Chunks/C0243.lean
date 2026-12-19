import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0243
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4804575232
theorem step0 : Link 4804575232 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4804575232 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4804575232 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4804575232 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4804575232 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2291 (select marks 3) ⟨5282694151873816382755,5282696940007606698659,24511225481812,24511238145447,Data.p0243,true⟩) 5284994712202365258485 5284997501568887572493 24511705301157 24511717968888 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2291 ⟨5282694151873816382755,5282696940007606698659,24511225481812,24511238145447,Data.p0243,true⟩) 5284994712202365258485 5284997501568887572493 24511705301157 24511717968888 = true :=
  finish (i:=2291) mask leaf
end Psi094.Range34.Chunks.C0243
