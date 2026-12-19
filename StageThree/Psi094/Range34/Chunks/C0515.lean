import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0515
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5375000576
theorem step0 : Link 5375000576 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5375000576 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5375000576 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5375000576 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5375000576 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5375000576 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5375000576 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5375000576 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5375000576 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2563 (select marks 7) ⟨5909863691484296051981,5909866828853381557669,24634579068198,24634592845945,Data.p0515,true⟩) 5912170973929683783790 5912174112628655951366 24635007976054 24635021757897 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2563 ⟨5909863691484296051981,5909866828853381557669,24634579068198,24634592845945,Data.p0515,true⟩) 5912170973929683783790 5912174112628655951366 24635007976054 24635021757897 = true :=
  finish (i:=2563) mask leaf

end Psi094.Range34.Chunks.C0515
