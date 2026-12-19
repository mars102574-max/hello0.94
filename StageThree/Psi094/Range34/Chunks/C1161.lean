import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1161
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6729760768
theorem step0 : Link 6729760768 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6729760768 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6729760768 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6729760768 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6729760768 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6729760768 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6729760768 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6729760768 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6729760768 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3209 (select marks 7) ⟨7399469539351277269896,7399473609549509045854,24881726686133,24881743109896,Data.p1161,true⟩) 7401778479929762816896 7401782551685482249404 24882069263978 24882085691837 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3209 ⟨7399469539351277269896,7399473609549509045854,24881726686133,24881743109896,Data.p1161,true⟩) 7401778479929762816896 7401782551685482249404 24882069263978 24882085691837 = true :=
  finish (i:=3209) mask leaf

end Psi094.Range34.Chunks.C1161
