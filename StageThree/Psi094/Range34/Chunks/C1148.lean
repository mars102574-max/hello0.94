import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1148
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6702497792
theorem step0 : Link 6702497792 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6702497792 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6702497792 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6702497792 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6702497792 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6702497792 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6702497792 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6702497792 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6702497792 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3196 (select marks 7) ⟨7369494285930676327017,7369498335948963294754,24877263433534,24877279804049,Data.p1148,true⟩) 7371800486400388930605 7371804537968645637913 24877607404635 24877623779246 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3196 ⟨7369494285930676327017,7369498335948963294754,24877263433534,24877279804049,Data.p1148,true⟩) 7371800486400388930605 7371804537968645637913 24877607404635 24877623779246 = true :=
  finish (i:=3196) mask leaf

end Psi094.Range34.Chunks.C1148
