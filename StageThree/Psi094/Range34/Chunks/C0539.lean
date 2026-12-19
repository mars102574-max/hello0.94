import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0539
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5425332224
theorem step0 : Link 5425332224 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5425332224 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5425332224 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5425332224 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5425332224 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5425332224 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5425332224 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5425332224 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5425332224 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2587 (select marks 7) ⟨5965196019692536018209,5965199189120788569604,24644826958256,24644840834307,Data.p0539,true⟩) 5967502006739370852514 5967505177504997646807 24645251887811 24645265767958 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2587 ⟨5965196019692536018209,5965199189120788569604,24644826958256,24644840834307,Data.p0539,true⟩) 5967502006739370852514 5967505177504997646807 24645251887811 24645265767958 = true :=
  finish (i:=2587) mask leaf

end Psi094.Range34.Chunks.C0539
