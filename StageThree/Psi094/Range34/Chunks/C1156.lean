import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1156
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6719275008
theorem step0 : Link 6719275008 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6719275008 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6719275008 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6719275008 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6719275008 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6719275008 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6719275008 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6719275008 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6719275008 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3204 (select marks 7) ⟨7387926271255171506621,7387930333675508820437,24880012193984,24880028597267,Data.p1156,true⟩) 7390234517858184535131 7390238581832683886640 24880355306358 24880371713737 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3204 ⟨7387926271255171506621,7387930333675508820437,24880012193984,24880028597267,Data.p1156,true⟩) 7390234517858184535131 7390238581832683886640 24880355306358 24880371713737 = true :=
  finish (i:=3204) mask leaf

end Psi094.Range34.Chunks.C1156
