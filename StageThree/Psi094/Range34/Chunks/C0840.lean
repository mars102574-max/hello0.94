import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0840
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6056574976
theorem step0 : Link 6056574976 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6056574976 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6056574976 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6056574976 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6056574976 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6056574976 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6056574976 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6056574976 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6056574976 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2888 (select marks 7) ⟨6659251875654298216267,6659255463887417266685,24765844306025,24765859414972,Data.p0840,true⟩) 6661562852098807774480 6661566441878539985707 24766224954952 24766240067995 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2888 ⟨6659251875654298216267,6659255463887417266685,24765844306025,24765859414972,Data.p0840,true⟩) 6661562852098807774480 6661566441878539985707 24766224954952 24766240067995 = true :=
  finish (i:=2888) mask leaf

end Psi094.Range34.Chunks.C0840
