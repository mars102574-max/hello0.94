import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0070
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4441767936
theorem step0 : Link 4441767936 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4441767936 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4441767936 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4441767936 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4441767936 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2118 (select marks 3) ⟨4883772830984178336827,4883775410324034042957,24424896478752,24424908433779,Data.p0070,true⟩) 4886082363837180364311 4886084944355561886664 24425415481102 24425427440225 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2118 ⟨4883772830984178336827,4883775410324034042957,24424896478752,24424908433779,Data.p0070,true⟩) 4886082363837180364311 4886084944355561886664 24425415481102 24425427440225 = true :=
  finish (i:=2118) mask leaf
end Psi094.Range34.Chunks.C0070
