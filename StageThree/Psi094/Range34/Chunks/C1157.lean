import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1157
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6721372160
theorem step0 : Link 6721372160 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6721372160 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6721372160 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6721372160 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6721372160 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6721372160 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6721372160 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6721372160 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6721372160 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3205 (select marks 7) ⟨7390234517858184535131,7390238581832683886640,24880355306358,24880371713737,Data.p1157,true⟩) 7392540619226233599266 7392544684752720638990 24880698311698 24880714723173 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3205 ⟨7390234517858184535131,7390238581832683886640,24880355306358,24880371713737,Data.p1157,true⟩) 7392540619226233599266 7392544684752720638990 24880698311698 24880714723173 = true :=
  finish (i:=3205) mask leaf

end Psi094.Range34.Chunks.C1157
