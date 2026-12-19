import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1895
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8269070336
theorem step0 : Link 8269070336 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8269070336 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8269070336 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8269070336 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8269070336 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8269070336 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8269070336 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8269070336 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8269070336 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8269070336 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8269070336 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3943 (select marks 9) ⟨9091946014707646146343,9091951324603484721026,25108204984208,25108224414435,Data.p1895,true⟩) 9094253396218521015641 9094258707925149146180 25108483797871 25108503232194 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3943 ⟨9091946014707646146343,9091951324603484721026,25108204984208,25108224414435,Data.p1895,true⟩) 9094253396218521015641 9094258707925149146180 25108483797871 25108503232194 = true :=
  finish (i:=3943) mask leaf

end Psi094.Range34.Chunks.C1895
