import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0858
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6094323712
theorem step0 : Link 6094323712 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6094323712 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6094323712 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6094323712 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6094323712 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6094323712 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6094323712 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6094323712 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6094323712 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2906 (select marks 7) ⟨6700773303784464358716,6700776918136706564137,24772675905163,24772691087838,Data.p0858,true⟩) 6703084426276052408845 6703088042079741185037 24773054196711 24773069383482 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2906 ⟨6700773303784464358716,6700776918136706564137,24772675905163,24772691087838,Data.p0858,true⟩) 6703084426276052408845 6703088042079741185037 24773054196711 24773069383482 = true :=
  finish (i:=2906) mask leaf

end Psi094.Range34.Chunks.C0858
