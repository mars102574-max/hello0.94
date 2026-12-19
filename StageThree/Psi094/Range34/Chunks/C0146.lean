import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0146
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4601151488
theorem step0 : Link 4601151488 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4601151488 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4601151488 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4601151488 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4601151488 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2194 (select marks 3) ⟨5059017969992874474785,5059020639807475005974,24463658601987,24463670868310,Data.p0146,true⟩) 5061326176490847409068 5061328847509146167330 24464159630137 24464171900556 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2194 ⟨5059017969992874474785,5059020639807475005974,24463658601987,24463670868310,Data.p0146,true⟩) 5061326176490847409068 5061328847509146167330 24464159630137 24464171900556 = true :=
  finish (i:=2194) mask leaf
end Psi094.Range34.Chunks.C0146
