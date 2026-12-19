import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1711
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7883194368
theorem step0 : Link 7883194368 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7883194368 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7883194368 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7883194368 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7883194368 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7883194368 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7883194368 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7883194368 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7883194368 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7883194368 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7883194368 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3759 (select marks 9) ⟨8667618296044818551167,8667623276465124763050,25055661007987,25055679684550,Data.p1711,true⟩) 8669924470105782760930 8669929452284635483760 25055953467664 25055972148323 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3759 ⟨8667618296044818551167,8667623276465124763050,25055661007987,25055679684550,Data.p1711,true⟩) 8669924470105782760930 8669929452284635483760 25055953467664 25055972148323 = true :=
  finish (i:=3759) mask leaf

end Psi094.Range34.Chunks.C1711
