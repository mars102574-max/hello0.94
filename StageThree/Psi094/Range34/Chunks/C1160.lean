import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1160
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6727663616
theorem step0 : Link 6727663616 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6727663616 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6727663616 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6727663616 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6727663616 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6727663616 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6727663616 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6727663616 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6727663616 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3208 (select marks 7) ⟨7397156263814571980002,7397160332453843811860,24881384001516,24881400421183,Data.p1160,true⟩) 7399469539351277269896 7399473609549509045854 24881726686133 24881743109896 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3208 ⟨7397156263814571980002,7397160332453843811860,24881384001516,24881400421183,Data.p1160,true⟩) 7399469539351277269896 7399473609549509045854 24881726686133 24881743109896 = true :=
  finish (i:=3208) mask leaf

end Psi094.Range34.Chunks.C1160
