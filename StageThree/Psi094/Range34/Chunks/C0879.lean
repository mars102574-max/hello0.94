import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0879
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6138363904
theorem step0 : Link 6138363904 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6138363904 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6138363904 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6138363904 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6138363904 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6138363904 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6138363904 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6138363904 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6138363904 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2927 (select marks 7) ⟨6749224135614561218174,6749227780471167014332,24780592823056,24780608091747,Data.p0879,true⟩) 6751523651583058497193 6751527297996763388595 24780968400965 24780983673752 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2927 ⟨6749224135614561218174,6749227780471167014332,24780592823056,24780608091747,Data.p0879,true⟩) 6751523651583058497193 6751527297996763388595 24780968400965 24780983673752 = true :=
  finish (i:=2927) mask leaf

end Psi094.Range34.Chunks.C0879
