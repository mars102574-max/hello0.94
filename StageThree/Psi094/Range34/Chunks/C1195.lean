import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1195
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6801063936
theorem step0 : Link 6801063936 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6801063936 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6801063936 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6801063936 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6801063936 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6801063936 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6801063936 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6801063936 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6801063936 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3243 (select marks 7) ⟨7477872013361564069730,7477876136748421727682,24893314865376,24893331428403,Data.p1195,true⟩) 7480174785079986108730 7480178910032252586903 24893653852119 24893670419242 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3243 ⟨7477872013361564069730,7477876136748421727682,24893314865376,24893331428403,Data.p1195,true⟩) 7480174785079986108730 7480178910032252586903 24893653852119 24893670419242 = true :=
  finish (i:=3243) mask leaf

end Psi094.Range34.Chunks.C1195
