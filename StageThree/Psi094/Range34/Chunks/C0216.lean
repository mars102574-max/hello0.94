import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0216
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4747952128
theorem step0 : Link 4747952128 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4747952128 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4747952128 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4747952128 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4747952128 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2264 (select marks 3) ⟨5220444519369351243804,5220447274274800170875,24498190570496,24498203123539,Data.p0216,true⟩) 5222747641553178629749 5222750397683511453581 24498676110828 24498688667967 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2264 ⟨5220444519369351243804,5220447274274800170875,24498190570496,24498203123539,Data.p0216,true⟩) 5222747641553178629749 5222750397683511453581 24498676110828 24498688667967 = true :=
  finish (i:=2264) mask leaf
end Psi094.Range34.Chunks.C0216
