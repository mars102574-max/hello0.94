import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1892
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8262778880
theorem step0 : Link 8262778880 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8262778880 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8262778880 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8262778880 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8262778880 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8262778880 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8262778880 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8262778880 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8262778880 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8262778880 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8262778880 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3940 (select marks 9) ⟨9085025417387541285204,9085030721823471694669,25107368118756,25107387536695,Data.p1892,true⟩) 9087326984939083549584 9087332291198684372524 25107647144687 25107666566722 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3940 ⟨9085025417387541285204,9085030721823471694669,25107368118756,25107387536695,Data.p1892,true⟩) 9087326984939083549584 9087332291198684372524 25107647144687 25107666566722 = true :=
  finish (i:=3940) mask leaf

end Psi094.Range34.Chunks.C1892
