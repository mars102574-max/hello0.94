import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0400
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5133828096
theorem step0 : Link 5133828096 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5133828096 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5133828096 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5133828096 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5133828096 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5133828096 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5133828096 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5133828096 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5133828096 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2448 (select marks 7) ⟨5644688427926406956181,5644691414554430850023,24584103981472,24584117288179,Data.p0400,true⟩) 5646989754583385860793 5646992742498300156009 24584553034197 24584566345000 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2448 ⟨5644688427926406956181,5644691414554430850023,24584103981472,24584117288179,Data.p0400,true⟩) 5646989754583385860793 5646992742498300156009 24584553034197 24584566345000 = true :=
  finish (i:=2448) mask leaf

end Psi094.Range34.Chunks.C0400
