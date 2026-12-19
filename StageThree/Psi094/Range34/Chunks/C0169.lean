import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0169
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4649385984
theorem step0 : Link 4649385984 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4649385984 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4649385984 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4649385984 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4649385984 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2217 (select marks 3) ⟨5112050984128916786660,5112053681771626062977,24475124878281,24475137238812,Data.p0169,true⟩) 5114360406859528796918 5114363105714422775794 24475620709718 24475633074345 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2217 ⟨5112050984128916786660,5112053681771626062977,24475124878281,24475137238812,Data.p0169,true⟩) 5114360406859528796918 5114363105714422775794 24475620709718 24475633074345 = true :=
  finish (i:=2217) mask leaf
end Psi094.Range34.Chunks.C0169
