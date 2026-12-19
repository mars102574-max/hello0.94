import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2187
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8881438720
theorem step0 : Link 8881438720 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8881438720 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8881438720 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8881438720 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8881438720 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8881438720 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8881438720 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8881438720 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8881438720 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8881438720 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8881438720 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4235 (select marks 9) ⟨9765246564298395041910,9765252420582746799773,25186754976598,25186775602857,Data.p2187,true⟩) 9767551523138635284161 9767557381334398291887 25187014568360 25187035198715 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4235 ⟨9765246564298395041910,9765252420582746799773,25186754976598,25186775602857,Data.p2187,true⟩) 9767551523138635284161 9767557381334398291887 25187014568360 25187035198715 = true :=
  finish (i:=4235) mask leaf

end Psi094.Range34.Chunks.C2187
