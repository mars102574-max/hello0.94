import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0244
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4806672384
theorem step0 : Link 4806672384 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4806672384 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4806672384 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4806672384 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4806672384 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2292 (select marks 3) ⟨5284994712202365258485,5284997501568887572493,24511705301157,24511717968888,Data.p0244,true⟩) 5287299423341507410348 5287302213943324518459 24512184911192 24512197583019 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2292 ⟨5284994712202365258485,5284997501568887572493,24511705301157,24511717968888,Data.p0244,true⟩) 5287299423341507410348 5287302213943324518459 24512184911192 24512197583019 = true :=
  finish (i:=2292) mask leaf
end Psi094.Range34.Chunks.C0244
