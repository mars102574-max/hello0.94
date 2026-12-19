import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1455
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7346323456
theorem step0 : Link 7346323456 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7346323456 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7346323456 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7346323456 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7346323456 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7346323456 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7346323456 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7346323456 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7346323456 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7346323456 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7346323456 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3503 (select marks 9) ⟨8077369978988050893421,8077374522321302929331,24978109556913,24978127184900,Data.p1455,true⟩) 8079671551396255844796 8079676096387154518098 24978423386747 24978441018830 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3503 ⟨8077369978988050893421,8077374522321302929331,24978109556913,24978127184900,Data.p1455,true⟩) 8079671551396255844796 8079676096387154518098 24978423386747 24978441018830 = true :=
  finish (i:=3503) mask leaf

end Psi094.Range34.Chunks.C1455
