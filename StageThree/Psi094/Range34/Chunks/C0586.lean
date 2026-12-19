import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0586
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5523898368
theorem step0 : Link 5523898368 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5523898368 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5523898368 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5523898368 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5523898368 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5523898368 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5523898368 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5523898368 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5523898368 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2634 (select marks 7) ⟨6073566943920837305547,6073570176649913699718,24664623218779,24664637287342,Data.p0586,true⟩) 6075863597372841821763 6075866831450128126056 24665040567460 24665054640119 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2634 ⟨6073566943920837305547,6073570176649913699718,24664623218779,24664637287342,Data.p0586,true⟩) 6075863597372841821763 6075866831450128126056 24665040567460 24665054640119 = true :=
  finish (i:=2634) mask leaf

end Psi094.Range34.Chunks.C0586
