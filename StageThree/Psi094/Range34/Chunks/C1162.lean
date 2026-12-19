import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1162
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6731857920
theorem step0 : Link 6731857920 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6731857920 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6731857920 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6731857920 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6731857920 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6731857920 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6731857920 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6731857920 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6731857920 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3210 (select marks 7) ⟨7401778479929762816896,7401782551685482249404,24882069263978,24882085691837,Data.p1162,true⟩) 7404081169508646763225 7404085242816897906965 24882411735114 24882428167069 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3210 ⟨7401778479929762816896,7401782551685482249404,24882069263978,24882085691837,Data.p1162,true⟩) 7404081169508646763225 7404085242816897906965 24882411735114 24882428167069 = true :=
  finish (i:=3210) mask leaf

end Psi094.Range34.Chunks.C1162
