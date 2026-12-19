import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0683
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5727322112
theorem step0 : Link 5727322112 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5727322112 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5727322112 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5727322112 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5727322112 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5727322112 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5727322112 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5727322112 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5727322112 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2731 (select marks 7) ⟨6297275722651176685960,6297279088661051410329,24704385979131,24704400445006,Data.p0683,true⟩) 6299580957081174176914 6299584324478061743608 24704788506989 24704802976960 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2731 ⟨6297275722651176685960,6297279088661051410329,24704385979131,24704400445006,Data.p0683,true⟩) 6299580957081174176914 6299584324478061743608 24704788506989 24704802976960 = true :=
  finish (i:=2731) mask leaf

end Psi094.Range34.Chunks.C0683
