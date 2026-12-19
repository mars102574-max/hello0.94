import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0035
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4368367616
theorem step0 : Link 4368367616 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4368367616 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4368367616 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4368367616 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4368367616 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2083 (select marks 3) ⟨4803079851022428332967,4803082389363919516394,24406575308504,24406587120171,Data.p0035,true⟩) 4805383014529949375076 4805385554034860496492 24407103029442 24407114845205 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2083 ⟨4803079851022428332967,4803082389363919516394,24406575308504,24406587120171,Data.p0035,true⟩) 4805383014529949375076 4805385554034860496492 24407103029442 24407114845205 = true :=
  finish (i:=2083) mask leaf
end Psi094.Range34.Chunks.C0035
