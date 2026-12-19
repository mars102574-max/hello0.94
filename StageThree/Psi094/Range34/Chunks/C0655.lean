import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0655
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5668601856
theorem step0 : Link 5668601856 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5668601856 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5668601856 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5668601856 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5668601856 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5668601856 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5668601856 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5668601856 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5668601856 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2703 (select marks 7) ⟨6232705647069964915690,6232708974203024831753,24693054949053,24693069300240,Data.p0655,true⟩) 6235012713447145555933 6235016041958320431262 24693461645901 24693476001184 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2703 ⟨6232705647069964915690,6232708974203024831753,24693054949053,24693069300240,Data.p0655,true⟩) 6235012713447145555933 6235016041958320431262 24693461645901 24693476001184 = true :=
  finish (i:=2703) mask leaf

end Psi094.Range34.Chunks.C0655
