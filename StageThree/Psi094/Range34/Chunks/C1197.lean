import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1197
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6805258240
theorem step0 : Link 6805258240 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6805258240 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6805258240 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6805258240 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6805258240 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6805258240 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6805258240 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6805258240 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6805258240 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3245 (select marks 7) ⟨7482472572118845537003,7482476698634718038236,24893992734380,24894009305599,Data.p1197,true⟩) 7484779551426352599554 7484783679509979065979 24894331512224 24894348087539 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3245 ⟨7482472572118845537003,7482476698634718038236,24893992734380,24894009305599,Data.p1197,true⟩) 7484779551426352599554 7484783679509979065979 24894331512224 24894348087539 = true :=
  finish (i:=3245) mask leaf

end Psi094.Range34.Chunks.C1197
