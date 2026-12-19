import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1191
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6792675328
theorem step0 : Link 6792675328 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6792675328 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6792675328 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6792675328 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6792675328 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6792675328 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6792675328 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6792675328 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6792675328 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3239 (select marks 7) ⟨7468660381198000303154,7468664498332436427703,24891957872298,24891974418941,Data.p1191,true⟩) 7470967993458442645883 7470972112158947222681 24892297277610 24892313828349 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3239 ⟨7468660381198000303154,7468664498332436427703,24891957872298,24891974418941,Data.p1191,true⟩) 7470967993458442645883 7470972112158947222681 24892297277610 24892313828349 = true :=
  finish (i:=3239) mask leaf

end Psi094.Range34.Chunks.C1191
