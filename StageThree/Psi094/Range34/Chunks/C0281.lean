import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0281
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4884267008
theorem step0 : Link 4884267008 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4884267008 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4884267008 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4884267008 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4884267008 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4884267008 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4884267008 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4884267008 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4884267008 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2329 (select marks 7) ⟨5370311006407333566928,5370313841780318618402,24529313000540,24529325819823,Data.p0281,true⟩) 5372623075793550271953 5372625912418473459319 24529784992774 24529797816153 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2329 ⟨5370311006407333566928,5370313841780318618402,24529313000540,24529325819823,Data.p0281,true⟩) 5372623075793550271953 5372625912418473459319 24529784992774 24529797816153 = true :=
  finish (i:=2329) mask leaf

end Psi094.Range34.Chunks.C0281
