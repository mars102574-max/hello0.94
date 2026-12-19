import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0447
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5232394240
theorem step0 : Link 5232394240 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5232394240 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5232394240 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5232394240 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5232394240 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5232394240 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5232394240 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5232394240 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5232394240 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2495 (select marks 7) ⟨5753069477277376965666,5753072524947160746095,24605013678749,24605027177968,Data.p0447,true⟩) 5755377768057096007058 5755380817033888900537 24605454274010 24605467777325 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2495 ⟨5753069477277376965666,5753072524947160746095,24605013678749,24605027177968,Data.p0447,true⟩) 5755377768057096007058 5755380817033888900537 24605454274010 24605467777325 = true :=
  finish (i:=2495) mask leaf

end Psi094.Range34.Chunks.C0447
