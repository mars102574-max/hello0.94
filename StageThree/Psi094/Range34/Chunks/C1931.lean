import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1931
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8344567808
theorem step0 : Link 8344567808 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8344567808 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8344567808 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8344567808 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8344567808 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8344567808 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8344567808 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8344567808 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8344567808 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8344567808 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8344567808 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3979 (select marks 9) ⟨9174962414983928712784,9174967790726892987784,25118197998804,25118217576487,Data.p1931,true⟩) 9177265741275934794097 9177271118839082812233 25118474290193 25118493871972 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3979 ⟨9174962414983928712784,9174967790726892987784,25118197998804,25118217576487,Data.p1931,true⟩) 9177265741275934794097 9177271118839082812233 25118474290193 25118493871972 = true :=
  finish (i:=3979) mask leaf

end Psi094.Range34.Chunks.C1931
