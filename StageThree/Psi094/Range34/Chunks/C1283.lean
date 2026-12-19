import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1283
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6985613312
theorem step0 : Link 6985613312 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6985613312 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6985613312 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6985613312 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6985613312 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6985613312 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6985613312 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6985613312 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6985613312 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6985613312 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6985613312 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3331 (select marks 9) ⟨7680752589001178133431,7680756851860619342267,24922752673991,24922769597466,Data.p1283,true⟩) 7683061161471622253705 7683065425930278266235 24923082706489 24923099634060 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3331 ⟨7680752589001178133431,7680756851860619342267,24922752673991,24922769597466,Data.p1283,true⟩) 7683061161471622253705 7683065425930278266235 24923082706489 24923099634060 = true :=
  finish (i:=3331) mask leaf

end Psi094.Range34.Chunks.C1283
