import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0116
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4538236928
theorem step0 : Link 4538236928 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4538236928 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4538236928 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4538236928 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4538236928 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2164 (select marks 3) ⟨4989842658947687296350,4989845292764821563212,24448520598358,24448532741801,Data.p0116,true⟩) 4992153031449652739017 4992155666461389284774 24449028570801 24449040718340 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2164 ⟨4989842658947687296350,4989845292764821563212,24448520598358,24448532741801,Data.p0116,true⟩) 4992153031449652739017 4992155666461389284774 24449028570801 24449040718340 = true :=
  finish (i:=2164) mask leaf
end Psi094.Range34.Chunks.C0116
