import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0206
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4726980608
theorem step0 : Link 4726980608 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4726980608 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4726980608 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4726980608 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4726980608 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2254 (select marks 3) ⟨5197373605282022189895,5197376347936283084780,24493323337744,24493335849827,Data.p0206,true⟩) 5199685516286730195406 5199688260167129949621 24493811031741 24493823547920 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2254 ⟨5197373605282022189895,5197376347936283084780,24493323337744,24493335849827,Data.p0206,true⟩) 5199685516286730195406 5199688260167129949621 24493811031741 24493823547920 = true :=
  finish (i:=2254) mask leaf
end Psi094.Range34.Chunks.C0206
