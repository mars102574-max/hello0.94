import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1235
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6884950016
theorem step0 : Link 6884950016 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6884950016 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6884950016 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6884950016 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6884950016 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6884950016 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6884950016 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6884950016 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6884950016 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6884950016 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6884950016 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3283 (select marks 9) ⟨7570080118416530821119,7570084304865844923535,24906793470445,24906810197312,Data.p1235,true⟩) 7572384174194636771339 7572388362223106606390 24907128327576 24907145058539 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3283 ⟨7570080118416530821119,7570084304865844923535,24906793470445,24906810197312,Data.p1235,true⟩) 7572384174194636771339 7572388362223106606390 24907128327576 24907145058539 = true :=
  finish (i:=3283) mask leaf

end Psi094.Range34.Chunks.C1235
