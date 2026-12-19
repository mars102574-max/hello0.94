import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1807
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8084520960
theorem step0 : Link 8084520960 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8084520960 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8084520960 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8084520960 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8084520960 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8084520960 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8084520960 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8084520960 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8084520960 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8084520960 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8084520960 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3855 (select marks 9) ⟨8889030398108187007690,8889035549125325287371,25083388296685,25083407366464,Data.p1807,true⟩) 8891332514385276917823 8891337667188865536341 25083673474200 25083692548075 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3855 ⟨8889030398108187007690,8889035549125325287371,25083388296685,25083407366464,Data.p1807,true⟩) 8891332514385276917823 8891337667188865536341 25083673474200 25083692548075 = true :=
  finish (i:=3855) mask leaf

end Psi094.Range34.Chunks.C1807
