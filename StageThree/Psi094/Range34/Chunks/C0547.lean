import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0547
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5442109440
theorem step0 : Link 5442109440 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5442109440 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5442109440 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5442109440 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5442109440 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5442109440 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5442109440 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5442109440 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5442109440 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2595 (select marks 7) ⟨5983638448176843416632,5983641628311180082883,24648221805259,24648235714078,Data.p0547,true⟩) 5985942419402696754842 5985945600949077110088 24648645425066 24648659337981 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2595 ⟨5983638448176843416632,5983641628311180082883,24648221805259,24648235714078,Data.p0547,true⟩) 5985942419402696754842 5985945600949077110088 24648645425066 24648659337981 = true :=
  finish (i:=2595) mask leaf

end Psi094.Range34.Chunks.C0547
