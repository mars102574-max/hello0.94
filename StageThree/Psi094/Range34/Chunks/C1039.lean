import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1039
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6473908224
theorem step0 : Link 6473908224 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6473908224 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6473908224 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6473908224 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6473908224 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6473908224 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6473908224 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6473908224 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6473908224 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3087 (select marks 7) ⟨7118107935660602361921,7118111818164786092390,24839110342655,24839126266706,Data.p1039,true⟩) 7120416225875477438490 7120420109893442426028 24839466457280 24839482385427 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3087 ⟨7118107935660602361921,7118111818164786092390,24839110342655,24839126266706,Data.p1039,true⟩) 7120416225875477438490 7120420109893442426028 24839466457280 24839482385427 = true :=
  finish (i:=3087) mask leaf

end Psi094.Range34.Chunks.C1039
