import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0428
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5192548352
theorem step0 : Link 5192548352 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5192548352 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5192548352 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5192548352 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5192548352 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5192548352 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5192548352 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5192548352 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5192548352 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2476 (select marks 7) ⟨5709251714996818047324,5709254737858594165265,24596608647208,24596622068603,Data.p0428,true⟩) 5711565083790278773046 5711568107955348173223 24597052622785 24597066048276 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2476 ⟨5709251714996818047324,5709254737858594165265,24596608647208,24596622068603,Data.p0428,true⟩) 5711565083790278773046 5711568107955348173223 24597052622785 24597066048276 = true :=
  finish (i:=2476) mask leaf

end Psi094.Range34.Chunks.C0428
