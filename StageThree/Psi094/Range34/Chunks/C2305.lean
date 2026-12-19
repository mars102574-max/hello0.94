import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2305
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9128902656
theorem step0 : Link 9128902656 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9128902656 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9128902656 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9128902656 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9128902656 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9128902656 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9128902656 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9128902656 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9128902656 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9128902656 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9128902656 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4353 (select marks 9) ⟨10037329724981724270836,10037335810598921148032,25216971384443,25216992494030,Data.p2305,true⟩) 10039629814288529397310 10039635901865926892968 25217223939996 25217245053679 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4353 ⟨10037329724981724270836,10037335810598921148032,25216971384443,25216992494030,Data.p2305,true⟩) 10039629814288529397310 10039635901865926892968 25217223939996 25217245053679 = true :=
  finish (i:=4353) mask leaf

end Psi094.Range34.Chunks.C2305
