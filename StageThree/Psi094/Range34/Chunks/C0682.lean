import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0682
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5725224960
theorem step0 : Link 5725224960 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5725224960 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5725224960 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5725224960 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5725224960 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5725224960 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5725224960 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5725224960 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5725224960 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2730 (select marks 7) ⟨6294969764069646958795,6294973128606953179856,24703983303849,24703997765628,Data.p0682,true⟩) 6297275722651176685960 6297279088661051410329 24704385979131 24704400445006 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2730 ⟨6294969764069646958795,6294973128606953179856,24703983303849,24703997765628,Data.p0682,true⟩) 6297275722651176685960 6297279088661051410329 24704385979131 24704400445006 = true :=
  finish (i:=2730) mask leaf

end Psi094.Range34.Chunks.C0682
