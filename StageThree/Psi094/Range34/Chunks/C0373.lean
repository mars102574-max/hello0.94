import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0373
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5077204992
theorem step0 : Link 5077204992 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5077204992 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5077204992 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5077204992 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5077204992 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5077204992 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5077204992 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5077204992 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5077204992 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2421 (select marks 7) ⟨5582432760519186901770,5582435712345330716362,24571909709164,24571922905279,Data.p0373,true⟩) 5584738179792157677923 5584741132898216365819 24572363768906 24572376969117 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2421 ⟨5582432760519186901770,5582435712345330716362,24571909709164,24571922905279,Data.p0373,true⟩) 5584738179792157677923 5584741132898216365819 24572363768906 24572376969117 = true :=
  finish (i:=2421) mask leaf

end Psi094.Range34.Chunks.C0373
