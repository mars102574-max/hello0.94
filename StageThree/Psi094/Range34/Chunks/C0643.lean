import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0643
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5643436032
theorem step0 : Link 5643436032 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5643436032 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5643436032 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5643436032 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5643436032 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5643436032 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5643436032 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5643436032 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5643436032 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2691 (select marks 7) ⟨6205024365460738100722,6205027676000456744338,24688162816744,24688177118779,Data.p0643,true⟩) 6207339060281143173236 6207342372199484147159 24688571326850 24688585632981 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2691 ⟨6205024365460738100722,6205027676000456744338,24688162816744,24688177118779,Data.p0643,true⟩) 6207339060281143173236 6207342372199484147159 24688571326850 24688585632981 = true :=
  finish (i:=2691) mask leaf

end Psi094.Range34.Chunks.C0643
