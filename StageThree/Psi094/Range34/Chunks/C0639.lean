import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0639
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5635047424
theorem step0 : Link 5635047424 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5635047424 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5635047424 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5635047424 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5635047424 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5635047424 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5635047424 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5635047424 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5635047424 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2687 (select marks 7) ⟨6195800815413164550532,6195804120462958467491,24686527256835,24686541542486,Data.p0639,true⟩) 6198108469387648030850 6198111775810483948557 24686936374963 24686950664710 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2687 ⟨6195800815413164550532,6195804120462958467491,24686527256835,24686541542486,Data.p0639,true⟩) 6198108469387648030850 6198111775810483948557 24686936374963 24686950664710 = true :=
  finish (i:=2687) mask leaf

end Psi094.Range34.Chunks.C0639
