import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2424
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9378463744
theorem step0 : Link 9378463744 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9378463744 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9378463744 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9378463744 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9378463744 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9378463744 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9378463744 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9378463744 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9378463744 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9378463744 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9378463744 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4472 (select marks 9) ⟨10311712853208128625010,10311719175164832526250,25246625432058,25246647029069,Data.p2424,true⟩) 10314024268735205080406 10314030592719976959854 25246871267789 25246892868896 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4472 ⟨10311712853208128625010,10311719175164832526250,25246625432058,25246647029069,Data.p2424,true⟩) 10314024268735205080406 10314030592719976959854 25246871267789 25246892868896 = true :=
  finish (i:=4472) mask leaf

end Psi094.Range34.Chunks.C2424
