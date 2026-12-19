import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0727
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5819596800
theorem step0 : Link 5819596800 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5819596800 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5819596800 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5819596800 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5819596800 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5819596800 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5819596800 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5819596800 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5819596800 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2775 (select marks 7) ⟨6398719987574862432372,6398723414945053223536,24721959259183,24721973905282,Data.p0727,true⟩) 6401029568602455565917 6401032997377431562600 24722355405724 24722370055919 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2775 ⟨6398719987574862432372,6398723414945053223536,24721959259183,24721973905282,Data.p0727,true⟩) 6401029568602455565917 6401032997377431562600 24722355405724 24722370055919 = true :=
  finish (i:=2775) mask leaf

end Psi094.Range34.Chunks.C0727
