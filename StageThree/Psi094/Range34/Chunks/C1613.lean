import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1613
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7677673472
theorem step0 : Link 7677673472 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7677673472 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7677673472 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7677673472 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7677673472 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7677673472 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7677673472 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7677673472 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7677673472 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7677673472 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7677673472 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3661 (select marks 9) ⟨8441647559460162491703,8441652369567534053385,25026615862649,25026634137804,Data.p1613,true⟩) 8443951185646067603638 8443955997473404116780 25026916150074 25026934429325 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3661 ⟨8441647559460162491703,8441652369567534053385,25026615862649,25026634137804,Data.p1613,true⟩) 8443951185646067603638 8443955997473404116780 25026916150074 25026934429325 = true :=
  finish (i:=3661) mask leaf

end Psi094.Range34.Chunks.C1613
