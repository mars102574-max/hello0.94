import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1596
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7642021888
theorem step0 : Link 7642021888 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7642021888 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7642021888 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7642021888 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7642021888 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7642021888 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7642021888 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7642021888 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7642021888 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7642021888 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7642021888 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3644 (select marks 9) ⟨8402453288866637942724,8402458069871499912838,25021498388320,25021516593843,Data.p1596,true⟩) 8404757607595813325559 8404762390311419308579 25021800076478 25021818286097 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3644 ⟨8402453288866637942724,8402458069871499912838,25021498388320,25021516593843,Data.p1596,true⟩) 8404757607595813325559 8404762390311419308579 25021800076478 25021818286097 = true :=
  finish (i:=3644) mask leaf

end Psi094.Range34.Chunks.C1596
