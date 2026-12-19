import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0018
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4332716032
theorem step0 : Link 4332716032 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4332716032 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4332716032 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4332716032 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4332716032 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2066 (select marks 3) ⟨4763864440194388957708,4763866958778232146895,24397565081275,24397576823310,Data.p0018,true⟩) 4766174792824268378102 4766177312569396190944 24398097143517 24398108889648 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2066 ⟨4763864440194388957708,4763866958778232146895,24397565081275,24397576823310,Data.p0018,true⟩) 4766174792824268378102 4766177312569396190944 24398097143517 24398108889648 = true :=
  finish (i:=2066) mask leaf
end Psi094.Range34.Chunks.C0018
