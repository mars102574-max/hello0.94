import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1267
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6952058880
theorem step0 : Link 6952058880 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6952058880 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6952058880 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6952058880 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6952058880 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6952058880 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6952058880 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6952058880 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6952058880 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6952058880 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6952058880 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3315 (select marks 9) ⟨7643864422412021520761,7643868659759949418962,24917458636523,24917475494462,Data.p1267,true⟩) 7646168629874193335243 7646172868814170880432 24917790261712 24917807123747 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3315 ⟨7643864422412021520761,7643868659759949418962,24917458636523,24917475494462,Data.p1267,true⟩) 7646168629874193335243 7646172868814170880432 24917790261712 24917807123747 = true :=
  finish (i:=3315) mask leaf

end Psi094.Range34.Chunks.C1267
