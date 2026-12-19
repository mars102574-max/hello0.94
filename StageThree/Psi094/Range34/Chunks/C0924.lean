import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0924
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6232735744
theorem step0 : Link 6232735744 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6232735744 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6232735744 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6232735744 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6232735744 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6232735744 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6232735744 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6232735744 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6232735744 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2972 (select marks 7) ⟨6852990603364657963007,6852994314173315849655,24797368090570,24797383543581,Data.p0924,true⟩) 6855296230237924357006 6855299942517148703266 24797737982648 24797753439755 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2972 ⟨6852990603364657963007,6852994314173315849655,24797368090570,24797383543581,Data.p0924,true⟩) 6855296230237924357006 6855299942517148703266 24797737982648 24797753439755 = true :=
  finish (i:=2972) mask leaf

end Psi094.Range34.Chunks.C0924
