import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2673
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9900654592
theorem step0 : Link 9900654592 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9900654592 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9900654592 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9900654592 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9900654592 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9900654592 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9900654592 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9900654592 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9900654592 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9900654592 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9900654592 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4721 (select marks 9) ⟨10885930447984067150969,10885937281264748283274,25306201734809,25306224351724,Data.p2673,true⟩) 10888235094371314805177 10888241929732615600804 25306434605647 25306457226658 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4721 ⟨10885930447984067150969,10885937281264748283274,25306201734809,25306224351724,Data.p2673,true⟩) 10888235094371314805177 10888241929732615600804 25306434605647 25306457226658 = true :=
  finish (i:=4721) mask leaf

end Psi094.Range34.Chunks.C2673
