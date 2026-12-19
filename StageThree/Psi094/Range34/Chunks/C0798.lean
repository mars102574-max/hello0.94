import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0798
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5968494592
theorem step0 : Link 5968494592 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5968494592 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5968494592 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5968494592 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5968494592 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5968494592 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5968494592 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5968494592 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5968494592 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2846 (select marks 7) ⟨6562417657342073723114,6562421185333760718975,24749736871832,24749751808747,Data.p0798,true⟩) 6564724722035334752369 6564728251455816465300 24750123137259 24750138078270 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2846 ⟨6562417657342073723114,6562421185333760718975,24749736871832,24749751808747,Data.p0798,true⟩) 6564724722035334752369 6564728251455816465300 24750123137259 24750138078270 = true :=
  finish (i:=2846) mask leaf

end Psi094.Range34.Chunks.C0798
