import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0600
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5553258496
theorem step0 : Link 5553258496 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5553258496 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5553258496 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5553258496 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5553258496 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5553258496 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5553258496 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5553258496 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5553258496 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2648 (select marks 7) ⟨6105844606276104779427,6105847857984981920627,24670451733358,24670465859265,Data.p0600,true⟩) 6108146366441253512058 6108149619506357065768 24670866875916 24670881005919 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2648 ⟨6105844606276104779427,6105847857984981920627,24670451733358,24670465859265,Data.p0600,true⟩) 6108146366441253512058 6108149619506357065768 24670866875916 24670881005919 = true :=
  finish (i:=2648) mask leaf

end Psi094.Range34.Chunks.C0600
