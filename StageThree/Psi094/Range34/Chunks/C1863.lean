import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1863
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8201961472
theorem step0 : Link 8201961472 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8201961472 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8201961472 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8201961472 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8201961472 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8201961472 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8201961472 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8201961472 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8201961472 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8201961472 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8201961472 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3911 (select marks 9) ⟨9018139508283114970591,9018144760017958390988,25099245409601,25099264708756,Data.p1863,true⟩) 9020449379667623412555 9020454633204000077851 25099526504260 25099545807511 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3911 ⟨9018139508283114970591,9018144760017958390988,25099245409601,25099264708756,Data.p1863,true⟩) 9020449379667623412555 9020454633204000077851 25099526504260 25099545807511 = true :=
  finish (i:=3911) mask leaf

end Psi094.Range34.Chunks.C1863
