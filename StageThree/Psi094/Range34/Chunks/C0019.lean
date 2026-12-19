import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0019
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4334813184
theorem step0 : Link 4334813184 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4334813184 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4334813184 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4334813184 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4334813184 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2067 (select marks 3) ⟨4766174792824268378102,4766177312569396190944,24398097143517,24398108889648,Data.p0019,true⟩) 4768478779030740512901 4768481299934302740254 24398628948410 24398640698637 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2067 ⟨4766174792824268378102,4766177312569396190944,24398097143517,24398108889648,Data.p0019,true⟩) 4768478779030740512901 4768481299934302740254 24398628948410 24398640698637 = true :=
  finish (i:=2067) mask leaf
end Psi094.Range34.Chunks.C0019
