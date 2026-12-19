import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1015
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6423576576
theorem step0 : Link 6423576576 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6423576576 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6423576576 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6423576576 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6423576576 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6423576576 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6423576576 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6423576576 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6423576576 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3063 (select marks 7) ⟨7062788119904821332767,7062791966126809595062,24830528804920,24830544630667,Data.p1015,true⟩) 7065097822709580656314 7065101670437784595165 24830887709431 24830903539274 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3063 ⟨7062788119904821332767,7062791966126809595062,24830528804920,24830544630667,Data.p1015,true⟩) 7065097822709580656314 7065101670437784595165 24830887709431 24830903539274 = true :=
  finish (i:=3063) mask leaf

end Psi094.Range34.Chunks.C1015
