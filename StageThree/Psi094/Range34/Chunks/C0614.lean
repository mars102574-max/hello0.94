import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0614
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5582618624
theorem step0 : Link 5582618624 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5582618624 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5582618624 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5582618624 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5582618624 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5582618624 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5582618624 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5582618624 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5582618624 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2662 (select marks 7) ⟨6138138558795432903518,6138141829561590814428,24676249513446,24676263696697,Data.p0614,true⟩) 6140446367525009875398 6140449639662224413955 24676662473082 24676676660429 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2662 ⟨6138138558795432903518,6138141829561590814428,24676249513446,24676263696697,Data.p0614,true⟩) 6140446367525009875398 6140449639662224413955 24676662473082 24676676660429 = true :=
  finish (i:=2662) mask leaf

end Psi094.Range34.Chunks.C0614
