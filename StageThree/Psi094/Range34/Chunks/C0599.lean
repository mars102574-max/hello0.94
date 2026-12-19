import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0599
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5551161344
theorem step0 : Link 5551161344 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5551161344 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5551161344 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5551161344 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5551161344 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5551161344 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5551161344 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5551161344 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5551161344 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2647 (select marks 7) ⟨6103531992963789700408,6103535243310485457121,24670036433994,24670050555805,Data.p0599,true⟩) 6105844606276104779427 6105847857984981920627 24670451733358 24670465859265 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2647 ⟨6103531992963789700408,6103535243310485457121,24670036433994,24670050555805,Data.p0599,true⟩) 6105844606276104779427 6105847857984981920627 24670451733358 24670465859265 = true :=
  finish (i:=2647) mask leaf

end Psi094.Range34.Chunks.C0599
