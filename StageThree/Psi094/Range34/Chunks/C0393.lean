import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0393
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5119148032
theorem step0 : Link 5119148032 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5119148032 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5119148032 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5119148032 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5119148032 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5119148032 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5119148032 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5119148032 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5119148032 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2441 (select marks 7) ⟨5628552651737160684991,5628555629351754851416,24580955466690,24580968744725,Data.p0393,true⟩) 5630857088263240457183 5630860067164070496323 24581405806896 24581419089027 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2441 ⟨5628552651737160684991,5628555629351754851416,24580955466690,24580968744725,Data.p0393,true⟩) 5630857088263240457183 5630860067164070496323 24581405806896 24581419089027 = true :=
  finish (i:=2441) mask leaf

end Psi094.Range34.Chunks.C0393
