import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2121
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8743026688
theorem step0 : Link 8743026688 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8743026688 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8743026688 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8743026688 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8743026688 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8743026688 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8743026688 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8743026688 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8743026688 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8743026688 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8743026688 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4169 (select marks 9) ⟨9613071289198299671044,9613077019533076955364,25169484972335,25169505328258,Data.p2121,true⟩) 9615375668270135808399 9615381400492343743873 25169748673279 25169769033298 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4169 ⟨9613071289198299671044,9613077019533076955364,25169484972335,25169505328258,Data.p2121,true⟩) 9615375668270135808399 9615381400492343743873 25169748673279 25169769033298 = true :=
  finish (i:=4169) mask leaf

end Psi094.Range34.Chunks.C2121
