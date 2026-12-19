import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0826
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6027214848
theorem step0 : Link 6027214848 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6027214848 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6027214848 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6027214848 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6027214848 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6027214848 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6027214848 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6027214848 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6027214848 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2874 (select marks 7) ⟨6626992813952114595673,6626996382048177088111,24760501337463,24760516389066,Data.p0826,true⟩) 6629293230875504960753 6629296800405471511938 24760883840320 24760898896019 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2874 ⟨6626992813952114595673,6626996382048177088111,24760501337463,24760516389066,Data.p0826,true⟩) 6629293230875504960753 6629296800405471511938 24760883840320 24760898896019 = true :=
  finish (i:=2874) mask leaf

end Psi094.Range34.Chunks.C0826
