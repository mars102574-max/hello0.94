import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0914
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6211764224
theorem step0 : Link 6211764224 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6211764224 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6211764224 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6211764224 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6211764224 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6211764224 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6211764224 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6211764224 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6211764224 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2962 (select marks 7) ⟨6829943815359391291753,6829947511481953902786,24793662309463,24793677721514,Data.p0914,true⟩) 6832247300162514547360 6832250997751261166994 24794033450132 24794048866279 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2962 ⟨6829943815359391291753,6829947511481953902786,24793662309463,24793677721514,Data.p0914,true⟩) 6832247300162514547360 6832250997751261166994 24794033450132 24794048866279 = true :=
  finish (i:=2962) mask leaf

end Psi094.Range34.Chunks.C0914
