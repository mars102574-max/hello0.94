import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2352
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9227468800
theorem step0 : Link 9227468800 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9227468800 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9227468800 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9227468800 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9227468800 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9227468800 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9227468800 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9227468800 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9227468800 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9227468800 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9227468800 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4400 (select marks 9) ⟨10145679046900406634782,10145685225265236461460,25228779226876,25228800528975,Data.p2352,true⟩) 10147985145336340422322 10147991325670822162934 25229029084960 25229050391155 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4400 ⟨10145679046900406634782,10145685225265236461460,25228779226876,25228800528975,Data.p2352,true⟩) 10147985145336340422322 10147991325670822162934 25229029084960 25229050391155 = true :=
  finish (i:=4400) mask leaf

end Psi094.Range34.Chunks.C2352
