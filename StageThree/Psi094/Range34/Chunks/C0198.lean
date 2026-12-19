import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0198
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4710203392
theorem step0 : Link 4710203392 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4710203392 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4710203392 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4710203392 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4710203392 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2246 (select marks 3) ⟨5178923754917314317654,5178926487798878633887,24489413978580,24489426457895,Data.p0198,true⟩) 5181227766486613847709 5181230500587394267615 24489903409309 24489915892720 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2246 ⟨5178923754917314317654,5178926487798878633887,24489413978580,24489426457895,Data.p0198,true⟩) 5181227766486613847709 5181230500587394267615 24489903409309 24489915892720 = true :=
  finish (i:=2246) mask leaf
end Psi094.Range34.Chunks.C0198
