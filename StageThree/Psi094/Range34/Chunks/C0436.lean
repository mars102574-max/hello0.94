import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0436
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5209325568
theorem step0 : Link 5209325568 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5209325568 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5209325568 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5209325568 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5209325568 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5209325568 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5209325568 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5209325568 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5209325568 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2484 (select marks 7) ⟨5727707963050619053278,5727710996383073040281,24600155442209,24600168896372,Data.p0436,true⟩) 5730013165917339475617 5730016200551218505597 24600597988196 24600611446455 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2484 ⟨5727707963050619053278,5727710996383073040281,24600155442209,24600168896372,Data.p0436,true⟩) 5730013165917339475617 5730016200551218505597 24600597988196 24600611446455 = true :=
  finish (i:=2484) mask leaf

end Psi094.Range34.Chunks.C0436
