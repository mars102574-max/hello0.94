import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0650
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5658116096
theorem step0 : Link 5658116096 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5658116096 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5658116096 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5658116096 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5658116096 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5658116096 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5658116096 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5658116096 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5658116096 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2698 (select marks 7) ⟨6221169185371072435337,6221172505534230673876,24691019205251,24691033535958,Data.p0650,true⟩) 6223471395020221403399 6223474716557114479903 24691426655659 24691440990462 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2698 ⟨6221169185371072435337,6221172505534230673876,24691019205251,24691033535958,Data.p0650,true⟩) 6223471395020221403399 6223474716557114479903 24691426655659 24691440990462 = true :=
  finish (i:=2698) mask leaf

end Psi094.Range34.Chunks.C0650
