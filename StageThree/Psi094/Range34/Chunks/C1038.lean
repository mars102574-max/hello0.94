import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1038
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6471811072
theorem step0 : Link 6471811072 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6471811072 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6471811072 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6471811072 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6471811072 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6471811072 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6471811072 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6471811072 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6471811072 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3086 (select marks 7) ⟨7115796784806193964115,7115800665795809127989,24838754112647,24838770032602,Data.p1038,true⟩) 7118107935660602361921 7118111818164786092390 24839110342655 24839126266706 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3086 ⟨7115796784806193964115,7115800665795809127989,24838754112647,24838770032602,Data.p1038,true⟩) 7118107935660602361921 7118111818164786092390 24839110342655 24839126266706 = true :=
  finish (i:=3086) mask leaf

end Psi094.Range34.Chunks.C1038
