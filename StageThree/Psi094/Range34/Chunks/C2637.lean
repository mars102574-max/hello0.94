import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2637
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9825157120
theorem step0 : Link 9825157120 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9825157120 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9825157120 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9825157120 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9825157120 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9825157120 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9825157120 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9825157120 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9825157120 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9825157120 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9825157120 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4685 (select marks 9) ⟨10802920336528554866631,10802927094501051546346,25297785366014,25297807835473,Data.p2637,true⟩) 10805226860145050484259 10805233620206239007723 25298020026083 25298042499638 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4685 ⟨10802920336528554866631,10802927094501051546346,25297785366014,25297807835473,Data.p2637,true⟩) 10805226860145050484259 10805233620206239007723 25298020026083 25298042499638 = true :=
  finish (i:=4685) mask leaf

end Psi094.Range34.Chunks.C2637
