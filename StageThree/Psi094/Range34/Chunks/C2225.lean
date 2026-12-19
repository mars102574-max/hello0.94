import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2225
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8961130496
theorem step0 : Link 8961130496 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8961130496 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8961130496 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8961130496 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8961130496 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8961130496 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8961130496 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8961130496 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8961130496 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8961130496 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8961130496 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4273 (select marks 9) ⟨9852859910799718082655,9852865840384874859489,25196576629316,25196597411223,Data.p2225,true⟩) 9855159236101892443524 9855165167606616929394 25196833912765 25196854698768 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4273 ⟨9852859910799718082655,9852865840384874859489,25196576629316,25196597411223,Data.p2225,true⟩) 9855159236101892443524 9855165167606616929394 25196833912765 25196854698768 = true :=
  finish (i:=4273) mask leaf

end Psi094.Range34.Chunks.C2225
