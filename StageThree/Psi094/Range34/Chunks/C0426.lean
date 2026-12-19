import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0426
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5188354048
theorem step0 : Link 5188354048 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5188354048 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5188354048 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5188354048 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5188354048 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5188354048 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5188354048 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5188354048 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5188354048 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2474 (select marks 7) ⟨5704641360824917265598,5704644381090330404412,24595720157860,24595733571063,Data.p0426,true⟩) 5706946467902326699336 5706949489465709698966 24596164492282 24596177909581 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2474 ⟨5704641360824917265598,5704644381090330404412,24595720157860,24595733571063,Data.p0426,true⟩) 5706946467902326699336 5706949489465709698966 24596164492282 24596177909581 = true :=
  finish (i:=2474) mask leaf

end Psi094.Range34.Chunks.C0426
