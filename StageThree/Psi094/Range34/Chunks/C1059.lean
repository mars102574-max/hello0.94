import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1059
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6515851264
theorem step0 : Link 6515851264 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6515851264 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6515851264 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6515851264 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6515851264 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6515851264 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6515851264 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6515851264 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6515851264 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3107 (select marks 7) ⟨7164248088043119701332,7164252000988228090610,24846210812106,24846226818077,Data.p1059,true⟩) 7166556913766017258794 7166560828230763072948 24846564634744 24846580644811 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3107 ⟨7164248088043119701332,7164252000988228090610,24846210812106,24846226818077,Data.p1059,true⟩) 7166556913766017258794 7166560828230763072948 24846564634744 24846580644811 = true :=
  finish (i:=3107) mask leaf

end Psi094.Range34.Chunks.C1059
