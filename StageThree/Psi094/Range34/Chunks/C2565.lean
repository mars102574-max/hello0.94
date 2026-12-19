import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2565
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9674162176
theorem step0 : Link 9674162176 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9674162176 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9674162176 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9674162176 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9674162176 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9674162176 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9674162176 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9674162176 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9674162176 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9674162176 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9674162176 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4613 (select marks 9) ⟨10636867818044931267142,10636874426627477488199,25280756849971,25280779024518,Data.p2565,true⟩) 10639178439528527629487 10639185050159241924228 25280995172273 25281017350916 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4613 ⟨10636867818044931267142,10636874426627477488199,25280756849971,25280779024518,Data.p2565,true⟩) 10639178439528527629487 10639185050159241924228 25280995172273 25281017350916 = true :=
  finish (i:=4613) mask leaf

end Psi094.Range34.Chunks.C2565
