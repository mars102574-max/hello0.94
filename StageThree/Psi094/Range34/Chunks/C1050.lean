import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1050
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6496976896
theorem step0 : Link 6496976896 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6496976896 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6496976896 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6496976896 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6496976896 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6496976896 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6496976896 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6496976896 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6496976896 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3098 (select marks 7) ⟨7143480861875283118675,7143484761030304637517,24843021274102,24843037243209,Data.p1050,true⟩) 7145785528126067597518 7145789428795618067062 24843376124472 24843392097675 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3098 ⟨7143480861875283118675,7143484761030304637517,24843021274102,24843037243209,Data.p1050,true⟩) 7145785528126067597518 7145789428795618067062 24843376124472 24843392097675 = true :=
  finish (i:=3098) mask leaf

end Psi094.Range34.Chunks.C1050
