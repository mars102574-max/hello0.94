import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2591
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9728688128
theorem step0 : Link 9728688128 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9728688128 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9728688128 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9728688128 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9728688128 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9728688128 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9728688128 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9728688128 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9728688128 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9728688128 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9728688128 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4639 (select marks 9) ⟨10696850154204062730096,10696856816508239060176,25286936502527,25286958783570,Data.p2591,true⟩) 10699156485337880419859 10699163149731285159709 25287173489244 25287195774383 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4639 ⟨10696850154204062730096,10696856816508239060176,25286936502527,25286958783570,Data.p2591,true⟩) 10699156485337880419859 10699163149731285159709 25287173489244 25287195774383 = true :=
  finish (i:=4639) mask leaf

end Psi094.Range34.Chunks.C2591
