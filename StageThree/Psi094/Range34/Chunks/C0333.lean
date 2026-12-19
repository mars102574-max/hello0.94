import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0333
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4993318912
theorem step0 : Link 4993318912 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4993318912 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4993318912 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4993318912 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4993318912 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4993318912 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4993318912 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4993318912 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4993318912 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2381 (select marks 7) ⟨5490202489506779516220,5490205390411171278309,24553591822684,24553604854959,Data.p0333,true⟩) 5492509628083700367452 5492512530255198215729 24554053508921 24554066545292 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2381 ⟨5490202489506779516220,5490205390411171278309,24553591822684,24553604854959,Data.p0333,true⟩) 5492509628083700367452 5492512530255198215729 24554053508921 24554066545292 = true :=
  finish (i:=2381) mask leaf

end Psi094.Range34.Chunks.C0333
