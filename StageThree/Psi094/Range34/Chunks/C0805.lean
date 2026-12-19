import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0805
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5983174656
theorem step0 : Link 5983174656 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5983174656 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5983174656 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5983174656 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5983174656 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5983174656 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5983174656 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5983174656 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5983174656 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2853 (select marks 7) ⟨6578582246843395698646,6578585784848408983909,24752437884470,24752452850057,Data.p0805,true⟩) 6580890256336304417770 6580893795772597186036 24752823202333 24752838172016 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2853 ⟨6578582246843395698646,6578585784848408983909,24752437884470,24752452850057,Data.p0805,true⟩) 6580890256336304417770 6580893795772597186036 24752823202333 24752838172016 = true :=
  finish (i:=2853) mask leaf

end Psi094.Range34.Chunks.C0805
