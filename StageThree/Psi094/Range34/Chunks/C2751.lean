import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2751
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 10064232448
theorem step0 : Link 10064232448 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 10064232448 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 10064232448 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 10064232448 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 10064232448 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 10064232448 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 10064232448 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 10064232448 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 10064232448 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 10064232448 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 10064232448 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4799 (select marks 9) ⟨11065772848671996326697,11065779846795228998158,25324219147501,25324242083904,Data.p2751,true⟩) 11068073285819985380445 11068080286047246586835 25324448233749 25324471174248 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4799 ⟨11065772848671996326697,11065779846795228998158,25324219147501,25324242083904,Data.p2751,true⟩) 11068073285819985380445 11068080286047246586835 25324448233749 25324471174248 = true :=
  finish (i:=4799) mask leaf

end Psi094.Range34.Chunks.C2751
