import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0440
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5217714176
theorem step0 : Link 5217714176 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5217714176 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5217714176 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5217714176 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5217714176 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5217714176 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5217714176 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5217714176 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5217714176 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2488 (select marks 7) ⟨5736930831388890555437,5736933869930385277573,24601924558412,24601938028959,Data.p0440,true⟩) 5739237454690615521107 5739240494535714418385 24602366393048 24602379867691 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2488 ⟨5736930831388890555437,5736933869930385277573,24601924558412,24601938028959,Data.p0440,true⟩) 5739237454690615521107 5739240494535714418385 24602366393048 24602379867691 = true :=
  finish (i:=2488) mask leaf

end Psi094.Range34.Chunks.C0440
