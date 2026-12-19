import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0768
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5905580032
theorem step0 : Link 5905580032 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5905580032 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5905580032 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5905580032 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5905580032 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5905580032 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5905580032 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5905580032 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5905580032 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2816 (select marks 7) ⟨6493246278747791782315,6493249763990643970652,24738085354431,24738100168466,Data.p0768,true⟩) 6495555077704268887478 6495558564365471191319 24738475734202 24738490552333 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2816 ⟨6493246278747791782315,6493249763990643970652,24738085354431,24738100168466,Data.p0768,true⟩) 6495555077704268887478 6495558564365471191319 24738475734202 24738490552333 = true :=
  finish (i:=2816) mask leaf

end Psi094.Range34.Chunks.C0768
