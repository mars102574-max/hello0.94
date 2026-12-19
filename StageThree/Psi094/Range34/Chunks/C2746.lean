import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2746
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 10053746688
theorem step0 : Link 10053746688 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 10053746688 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 10053746688 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 10053746688 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 10053746688 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 10053746688 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 10053746688 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 10053746688 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 10053746688 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 10053746688 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 10053746688 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4794 (select marks 9) ⟨11054255363570427898456,11054262351056130263837,25323072999726,25323095915649,Data.p2746,true⟩) 11056566623546549004035 11056573613166106074463 25323302324882 25323325244901 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4794 ⟨11054255363570427898456,11054262351056130263837,25323072999726,25323095915649,Data.p2746,true⟩) 11056566623546549004035 11056573613166106074463 25323302324882 25323325244901 = true :=
  finish (i:=4794) mask leaf

end Psi094.Range34.Chunks.C2746
