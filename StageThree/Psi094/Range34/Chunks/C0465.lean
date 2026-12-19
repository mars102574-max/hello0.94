import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0465
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5270142976
theorem step0 : Link 5270142976 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5270142976 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5270142976 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5270142976 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5270142976 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5270142976 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5270142976 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5270142976 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5270142976 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2513 (select marks 7) ⟨5794581444556310387604,5794584515783505418377,24612917505835,24612931078782,Data.p0465,true⟩) 5796882797372627380726 5796885869909040526418 24613354945828 24613368522871 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2513 ⟨5794581444556310387604,5794584515783505418377,24612917505835,24612931078782,Data.p0465,true⟩) 5796882797372627380726 5796885869909040526418 24613354945828 24613368522871 = true :=
  finish (i:=2513) mask leaf

end Psi094.Range34.Chunks.C0465
