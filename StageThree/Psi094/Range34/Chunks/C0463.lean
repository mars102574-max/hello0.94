import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0463
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5265948672
theorem step0 : Link 5265948672 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5265948672 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5265948672 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5265948672 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5265948672 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5265948672 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5265948672 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5265948672 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5265948672 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2511 (select marks 7) ⟨5789967749139449723044,5789970817742960863049,24612042103392,24612055668147,Data.p0463,true⟩) 5792275554695282311118 5792278624611022704749 24612479891731 24612493460582 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2511 ⟨5789967749139449723044,5789970817742960863049,24612042103392,24612055668147,Data.p0463,true⟩) 5792275554695282311118 5792278624611022704749 24612479891731 24612493460582 = true :=
  finish (i:=2511) mask leaf

end Psi094.Range34.Chunks.C0463
