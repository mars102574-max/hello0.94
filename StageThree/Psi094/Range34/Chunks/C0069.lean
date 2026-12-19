import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0069
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4439670784
theorem step0 : Link 4439670784 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4439670784 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4439670784 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4439670784 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4439670784 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2117 (select marks 3) ⟨4881471163128471441723,4881473741294153420843,24424377231301,24424389182232,Data.p0069,true⟩) 4883772830984178336827 4883775410324034042957 24424896478752 24424908433779 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2117 ⟨4881471163128471441723,4881473741294153420843,24424377231301,24424389182232,Data.p0069,true⟩) 4883772830984178336827 4883775410324034042957 24424896478752 24424908433779 = true :=
  finish (i:=2117) mask leaf
end Psi094.Range34.Chunks.C0069
