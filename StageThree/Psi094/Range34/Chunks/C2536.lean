import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2536
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9613344768
theorem step0 : Link 9613344768 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9613344768 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9613344768 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9613344768 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9613344768 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9613344768 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9613344768 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9613344768 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9613344768 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9613344768 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9613344768 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4584 (select marks 9) ⟨10569990220788469271045,10569996769884875958172,25273822935677,25273844991440,Data.p2536,true⟩) 10572293043464530001228 10572299594608720090886 25274062765540 25274084825399 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4584 ⟨10569990220788469271045,10569996769884875958172,25273822935677,25273844991440,Data.p2536,true⟩) 10572293043464530001228 10572299594608720090886 25274062765540 25274084825399 = true :=
  finish (i:=4584) mask leaf

end Psi094.Range34.Chunks.C2536
