import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1842
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8157921280
theorem step0 : Link 8157921280 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8157921280 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8157921280 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8157921280 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8157921280 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8157921280 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8157921280 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8157921280 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8157921280 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8157921280 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8157921280 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3890 (select marks 9) ⟨8969704662868847436898,8969709876788465203390,25093325760037,25093344973176,Data.p1842,true⟩) 8972012509030087378969 8972017724742308820047 25093608371991 25093627589226 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3890 ⟨8969704662868847436898,8969709876788465203390,25093325760037,25093344973176,Data.p1842,true⟩) 8972012509030087378969 8972017724742308820047 25093608371991 25093627589226 = true :=
  finish (i:=3890) mask leaf

end Psi094.Range34.Chunks.C1842
