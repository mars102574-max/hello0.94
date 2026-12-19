import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0287
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4896849920
theorem step0 : Link 4896849920 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4896849920 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4896849920 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4896849920 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4896849920 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4896849920 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4896849920 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4896849920 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4896849920 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2335 (select marks 7) ⟨5384153557151209028220,5384156400076075022753,24532141919481,24532154763340,Data.p0287,true⟩) 5386453553365953455780 5386456397538270358577 24532612699139 24532625547094 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2335 ⟨5384153557151209028220,5384156400076075022753,24532141919481,24532154763340,Data.p0287,true⟩) 5386453553365953455780 5386456397538270358577 24532612699139 24532625547094 = true :=
  finish (i:=2335) mask leaf

end Psi094.Range34.Chunks.C0287
