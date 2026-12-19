import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1198
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6807355392
theorem step0 : Link 6807355392 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6807355392 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6807355392 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6807355392 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6807355392 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6807355392 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6807355392 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6807355392 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6807355392 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3246 (select marks 7) ⟨7484779551426352599554,7484783679509979065979,24894331512224,24894348087539,Data.p1198,true⟩) 7487088952028477462754 7487093081681853919638 24894670185716 24894686765127 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3246 ⟨7484779551426352599554,7484783679509979065979,24894331512224,24894348087539,Data.p1198,true⟩) 7487088952028477462754 7487093081681853919638 24894670185716 24894686765127 = true :=
  finish (i:=3246) mask leaf

end Psi094.Range34.Chunks.C1198
