import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0517
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5379194880
theorem step0 : Link 5379194880 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5379194880 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5379194880 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5379194880 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5379194880 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5379194880 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5379194880 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5379194880 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5379194880 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2565 (select marks 7) ⟨5914476719855488733270,5914479859883806777112,24635436716660,24635450502599,Data.p0517,true⟩) 5916785289715278004130 5916788431074915780028 24635865290147 24635879080182 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2565 ⟨5914476719855488733270,5914479859883806777112,24635436716660,24635450502599,Data.p0517,true⟩) 5916785289715278004130 5916788431074915780028 24635865290147 24635879080182 = true :=
  finish (i:=2565) mask leaf

end Psi094.Range34.Chunks.C0517
