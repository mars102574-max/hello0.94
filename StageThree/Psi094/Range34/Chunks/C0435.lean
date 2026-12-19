import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0435
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5207228416
theorem step0 : Link 5207228416 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5207228416 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5207228416 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5207228416 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5207228416 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5207228416 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5207228416 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5207228416 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5207228416 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2483 (select marks 7) ⟨5725400919726263212282,5725403951756531410807,24599712718029,24599726168096,Data.p0435,true⟩) 5727707963050619053278 5727710996383073040281 24600155442209 24600168896372 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2483 ⟨5725400919726263212282,5725403951756531410807,24599712718029,24599726168096,Data.p0435,true⟩) 5727707963050619053278 5727710996383073040281 24600155442209 24600168896372 = true :=
  finish (i:=2483) mask leaf

end Psi094.Range34.Chunks.C0435
