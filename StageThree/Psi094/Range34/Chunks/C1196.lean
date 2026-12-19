import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1196
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6803161088
theorem step0 : Link 6803161088 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6803161088 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6803161088 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6803161088 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6803161088 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6803161088 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6803161088 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6803161088 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6803161088 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3244 (select marks 7) ⟨7480174785079986108730,7480178910032252586903,24893653852119,24893670419242,Data.p1196,true⟩) 7482472572118845537003 7482476698634718038236 24893992734380 24894009305599 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3244 ⟨7480174785079986108730,7480178910032252586903,24893653852119,24893670419242,Data.p1196,true⟩) 7482472572118845537003 7482476698634718038236 24893992734380 24894009305599 = true :=
  finish (i:=3244) mask leaf

end Psi094.Range34.Chunks.C1196
