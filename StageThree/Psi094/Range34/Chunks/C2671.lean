import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2671
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9896460288
theorem step0 : Link 9896460288 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9896460288 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9896460288 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9896460288 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9896460288 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9896460288 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9896460288 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9896460288 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9896460288 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9896460288 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9896460288 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4719 (select marks 9) ⟨10881309932448995122852,10881316761519759707666,25305735845116,25305758453839,Data.p2671,true⟩) 10883621887745222369826 10883628718922290668671 25305968814637 25305991427456 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4719 ⟨10881309932448995122852,10881316761519759707666,25305735845116,25305758453839,Data.p2671,true⟩) 10883621887745222369826 10883628718922290668671 25305968814637 25305991427456 = true :=
  finish (i:=4719) mask leaf

end Psi094.Range34.Chunks.C2671
