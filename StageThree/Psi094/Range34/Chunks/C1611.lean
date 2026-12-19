import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1611
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7673479168
theorem step0 : Link 7673479168 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7673479168 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7673479168 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7673479168 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7673479168 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7673479168 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7673479168 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7673479168 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7673479168 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7673479168 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7673479168 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3659 (select marks 9) ⟨8437040978019338441193,8437045784706032786674,25026015041646,25026033308609,Data.p1611,true⟩) 8439340006727127995969 8439344815119059949683 25026315493187 25026333764246 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3659 ⟨8437040978019338441193,8437045784706032786674,25026015041646,25026033308609,Data.p1611,true⟩) 8439340006727127995969 8439344815119059949683 25026315493187 25026333764246 = true :=
  finish (i:=3659) mask leaf

end Psi094.Range34.Chunks.C1611
