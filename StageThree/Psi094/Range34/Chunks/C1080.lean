import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1080
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6559891456
theorem step0 : Link 6559891456 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6559891456 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6559891456 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6559891456 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6559891456 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6559891456 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6559891456 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6559891456 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6559891456 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3128 (select marks 7) ⟨7212671277040672646894,7212675222079306193641,24853617281241,24853633373228,Data.p1080,true⟩) 7214985525529992929997 7214989472100016649417 24853968728829 24853984824912 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3128 ⟨7212671277040672646894,7212675222079306193641,24853617281241,24853633373228,Data.p1080,true⟩) 7214985525529992929997 7214989472100016649417 24853968728829 24853984824912 = true :=
  finish (i:=3128) mask leaf

end Psi094.Range34.Chunks.C1080
