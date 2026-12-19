import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0068
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4437573632
theorem step0 : Link 4437573632 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4437573632 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4437573632 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4437573632 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4437573632 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2116 (select marks 3) ⟨4879173342186663092458,4879175919180478054247,24423857738515,24423869685350,Data.p0068,true⟩) 4881471163128471441723 4881473741294153420843 24424377231301 24424389182232 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2116 ⟨4879173342186663092458,4879175919180478054247,24423857738515,24423869685350,Data.p0068,true⟩) 4881471163128471441723 4881473741294153420843 24424377231301 24424389182232 = true :=
  finish (i:=2116) mask leaf
end Psi094.Range34.Chunks.C0068
