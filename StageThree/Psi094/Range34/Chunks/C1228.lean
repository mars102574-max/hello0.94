import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1228
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6870269952
theorem step0 : Link 6870269952 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6870269952 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6870269952 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6870269952 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6870269952 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6870269952 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6870269952 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6870269952 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6870269952 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6870269952 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6870269952 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3276 (select marks 9) ⟨7553941152174262181180,7553945327573504798282,24904446610654,24904463308849,Data.p1228,true⟩) 7556251179668971312510 7556255356650327671405 24904782183190 24904798885481 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3276 ⟨7553941152174262181180,7553945327573504798282,24904446610654,24904463308849,Data.p1228,true⟩) 7556251179668971312510 7556255356650327671405 24904782183190 24904798885481 = true :=
  finish (i:=3276) mask leaf

end Psi094.Range34.Chunks.C1228
