import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0808
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5989466112
theorem step0 : Link 5989466112 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5989466112 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5989466112 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5989466112 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5989466112 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5989466112 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5989466112 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5989466112 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5989466112 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2856 (select marks 7) ⟨6585498622960221080892,6585502165255092907947,24753593433191,24753608411066,Data.p0808,true⟩) 6587799462577521293665 6587803006299700821997 24753978346375 24753993328346 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2856 ⟨6585498622960221080892,6585502165255092907947,24753593433191,24753608411066,Data.p0808,true⟩) 6587799462577521293665 6587803006299700821997 24753978346375 24753993328346 = true :=
  finish (i:=2856) mask leaf

end Psi094.Range34.Chunks.C0808
