import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0439
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5215617024
theorem step0 : Link 5215617024 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5215617024 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5215617024 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5215617024 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5215617024 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5215617024 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5215617024 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5215617024 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5215617024 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2487 (select marks 7) ⟨5734630350704114096486,5734633387945727777835,24601482546152,24601496012603,Data.p0439,true⟩) 5736930831388890555437 5736933869930385277573 24601924558412 24601938028959 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2487 ⟨5734630350704114096486,5734633387945727777835,24601482546152,24601496012603,Data.p0439,true⟩) 5736930831388890555437 5736933869930385277573 24601924558412 24601938028959 = true :=
  finish (i:=2487) mask leaf

end Psi094.Range34.Chunks.C0439
