import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1499
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7438598144
theorem step0 : Link 7438598144 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7438598144 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7438598144 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7438598144 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7438598144 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7438598144 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7438598144 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7438598144 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7438598144 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7438598144 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7438598144 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3547 (select marks 9) ⟨8178822926644560454790,8178827543639622276377,24991834024816,24991851833027,Data.p1499,true⟩) 8181129062385774878597 8181133681057679029890 24992143962140 24992161774447 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3547 ⟨8178822926644560454790,8178827543639622276377,24991834024816,24991851833027,Data.p1499,true⟩) 8181129062385774878597 8181133681057679029890 24992143962140 24992161774447 = true :=
  finish (i:=3547) mask leaf

end Psi094.Range34.Chunks.C1499
