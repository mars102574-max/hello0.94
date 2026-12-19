import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1092
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6585057280
theorem step0 : Link 6585057280 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6585057280 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6585057280 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6585057280 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6585057280 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6585057280 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6585057280 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6585057280 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6585057280 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3140 (select marks 7) ⟨7240353961634625482123,7240357925148853385213,24857827256172,24857843397311,Data.p1092,true⟩) 7242657614826887299217 7242661579869708424792 24858177360858 24858193506093 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3140 ⟨7240353961634625482123,7240357925148853385213,24857827256172,24857843397311,Data.p1092,true⟩) 7242657614826887299217 7242661579869708424792 24858177360858 24858193506093 = true :=
  finish (i:=3140) mask leaf

end Psi094.Range34.Chunks.C1092
