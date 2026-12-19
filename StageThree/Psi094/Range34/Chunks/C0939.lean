import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0939
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6264193024
theorem step0 : Link 6264193024 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6264193024 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6264193024 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6264193024 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6264193024 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6264193024 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6264193024 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6264193024 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6264193024 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2987 (select marks 7) ⟨6887570458759181797366,6887574191665838282573,24802903448020,24802918962471,Data.p0939,true⟩) 6889873102989584707962 6889876837372130471193 24803271482889 24803287001436 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2987 ⟨6887570458759181797366,6887574191665838282573,24802903448020,24802918962471,Data.p0939,true⟩) 6889873102989584707962 6889876837372130471193 24803271482889 24803287001436 = true :=
  finish (i:=2987) mask leaf

end Psi094.Range34.Chunks.C0939
