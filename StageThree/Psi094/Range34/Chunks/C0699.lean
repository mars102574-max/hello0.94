import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0699
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5760876544
theorem step0 : Link 5760876544 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5760876544 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5760876544 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5760876544 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5760876544 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5760876544 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5760876544 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5760876544 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5760876544 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2747 (select marks 7) ⟨6334172211564796988160,6334175599814237882052,24710808807548,24710823338959,Data.p0699,true⟩) 6336480800516258958116 6336484190160142568613 24711208991276 24711223526783 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2747 ⟨6334172211564796988160,6334175599814237882052,24710808807548,24710823338959,Data.p0699,true⟩) 6336480800516258958116 6336484190160142568613 24711208991276 24711223526783 = true :=
  finish (i:=2747) mask leaf

end Psi094.Range34.Chunks.C0699
