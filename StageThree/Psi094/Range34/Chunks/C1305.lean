import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1305
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7031750656
theorem step0 : Link 7031750656 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7031750656 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7031750656 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7031750656 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7031750656 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7031750656 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7031750656 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7031750656 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7031750656 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7031750656 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7031750656 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3353 (select marks 9) ⟨7731495979277645369162,7731500277524557312573,24929990602925,24930007616512,Data.p1305,true⟩) 7733799537995665686583 7733803837846086120174 24930318470290 24930335487973 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3353 ⟨7731495979277645369162,7731500277524557312573,24929990602925,24930007616512,Data.p1305,true⟩) 7733799537995665686583 7733803837846086120174 24930318470290 24930335487973 = true :=
  finish (i:=3353) mask leaf

end Psi094.Range34.Chunks.C1305
