import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0923
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6230638592
theorem step0 : Link 6230638592 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6230638592 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6230638592 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6230638592 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6230638592 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6230638592 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6230638592 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6230638592 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6230638592 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2971 (select marks 7) ⟨6850682196426751118961,6850685905762944324963,24796998074008,24797013522923,Data.p0923,true⟩) 6852990603364657963007 6852994314173315849655 24797368090570 24797383543581 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2971 ⟨6850682196426751118961,6850685905762944324963,24796998074008,24797013522923,Data.p0923,true⟩) 6852990603364657963007 6852994314173315849655 24797368090570 24797383543581 = true :=
  finish (i:=2971) mask leaf

end Psi094.Range34.Chunks.C0923
