import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1022
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6438256640
theorem step0 : Link 6438256640 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6438256640 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6438256640 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6438256640 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6438256640 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6438256640 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6438256640 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6438256640 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6438256640 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3070 (select marks 7) ⟨7078924446206577938865,7078928302956865324448,24833038679696,24833054534115,Data.p1022,true⟩) 7081224672669968608196 7081228530922763275518 24833396765984 24833412624499 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3070 ⟨7078924446206577938865,7078928302956865324448,24833038679696,24833054534115,Data.p1022,true⟩) 7081224672669968608196 7081228530922763275518 24833396765984 24833412624499 = true :=
  finish (i:=3070) mask leaf

end Psi094.Range34.Chunks.C1022
