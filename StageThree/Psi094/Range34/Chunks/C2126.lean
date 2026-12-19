import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2126
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8753512448
theorem step0 : Link 8753512448 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8753512448 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8753512448 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8753512448 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8753512448 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8753512448 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8753512448 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8753512448 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8753512448 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8753512448 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8753512448 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4174 (select marks 9) ⟨9624585409377586059745,9624591149192441924912,25170802845052,25170823221455,Data.p2126,true⟩) 9626890601319995244340 9626896343033880638687 25171066230145 25171086610644 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4174 ⟨9624585409377586059745,9624591149192441924912,25170802845052,25170823221455,Data.p2126,true⟩) 9626890601319995244340 9626896343033880638687 25171066230145 25171086610644 = true :=
  finish (i:=4174) mask leaf

end Psi094.Range34.Chunks.C2126
