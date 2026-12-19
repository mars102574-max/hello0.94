import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1898
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8275361792
theorem step0 : Link 8275361792 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8275361792 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8275361792 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8275361792 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8275361792 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8275361792 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8275361792 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8275361792 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8275361792 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8275361792 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8275361792 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3946 (select marks 9) ⟨9098870106658429515486,9098875421995418147110,25109041213177,25109060655692,Data.p1898,true⟩) 9101181406699955245748 9101186723864319516412 25109319814892 25109339261503 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3946 ⟨9098870106658429515486,9098875421995418147110,25109041213177,25109060655692,Data.p1898,true⟩) 9101181406699955245748 9101186723864319516412 25109319814892 25109339261503 = true :=
  finish (i:=3946) mask leaf

end Psi094.Range34.Chunks.C1898
