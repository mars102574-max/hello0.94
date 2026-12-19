import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1295
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7010779136
theorem step0 : Link 7010779136 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7010779136 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7010779136 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7010779136 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7010779136 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7010779136 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7010779136 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7010779136 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7010779136 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7010779136 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7010779136 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3343 (select marks 9) ⟨7708427808459659725304,7708432090671559151791,24926706540693,24926723513320,Data.p1295,true⟩) 7710735500780625493468 7710739784595372579275 24927035388676 24927052365399 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3343 ⟨7708427808459659725304,7708432090671559151791,24926706540693,24926723513320,Data.p1295,true⟩) 7710735500780625493468 7710739784595372579275 24927035388676 24927052365399 = true :=
  finish (i:=3343) mask leaf

end Psi094.Range34.Chunks.C1295
