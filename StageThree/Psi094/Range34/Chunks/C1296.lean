import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1296
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7012876288
theorem step0 : Link 7012876288 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7012876288 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7012876288 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7012876288 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7012876288 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7012876288 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7012876288 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7012876288 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7012876288 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7012876288 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7012876288 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3344 (select marks 9) ⟨7710735500780625493468,7710739784595372579275,24927035388676,24927052365399,Data.p1296,true⟩) 7713042313711748124242 7713046599127455230335 24927364138340 24927381119159 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3344 ⟨7710735500780625493468,7710739784595372579275,24927035388676,24927052365399,Data.p1296,true⟩) 7713042313711748124242 7713046599127455230335 24927364138340 24927381119159 = true :=
  finish (i:=3344) mask leaf

end Psi094.Range34.Chunks.C1296
