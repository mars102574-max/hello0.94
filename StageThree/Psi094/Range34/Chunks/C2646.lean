import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2646
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9844031488
theorem step0 : Link 9844031488 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9844031488 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9844031488 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9844031488 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9844031488 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9844031488 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9844031488 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9844031488 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9844031488 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9844031488 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9844031488 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4694 (select marks 9) ⟨10823673414452607305425,10823680191212316098959,25299895505813,25299918012136,Data.p2646,true⟩) 10825971047729469069086 10825977826573236750547 25300129716000 25300152226419 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4694 ⟨10823673414452607305425,10823680191212316098959,25299895505813,25299918012136,Data.p2646,true⟩) 10825971047729469069086 10825977826573236750547 25300129716000 25300152226419 = true :=
  finish (i:=4694) mask leaf

end Psi094.Range34.Chunks.C2646
