import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1084
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6568280064
theorem step0 : Link 6568280064 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6568280064 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6568280064 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6568280064 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6568280064 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6568280064 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6568280064 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6568280064 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6568280064 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3132 (select marks 7) ⟨7221896380168752554165,7221900331317360017818,24855022398088,24855038506459,Data.p1084,true⟩) 7224207863847490098638 7224211816527920704140 24855373396904 24855389509371 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3132 ⟨7221896380168752554165,7221900331317360017818,24855022398088,24855038506459,Data.p1084,true⟩) 7224207863847490098638 7224211816527920704140 24855373396904 24855389509371 = true :=
  finish (i:=3132) mask leaf

end Psi094.Range34.Chunks.C1084
