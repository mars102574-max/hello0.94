import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1385
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7199522816
theorem step0 : Link 7199522816 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7199522816 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7199522816 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7199522816 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7199522816 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7199522816 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7199522816 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7199522816 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7199522816 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7199522816 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7199522816 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3433 (select marks 9) ⟨7915950646539463056709,7915955074315941949647,24955915838191,24955933179458,Data.p1385,true⟩) 7918254150492094939104 7918258580071585660325 24956236066239 24956253411602 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3433 ⟨7915950646539463056709,7915955074315941949647,24955915838191,24955933179458,Data.p1385,true⟩) 7918254150492094939104 7918258580071585660325 24956236066239 24956253411602 = true :=
  finish (i:=3433) mask leaf

end Psi094.Range34.Chunks.C1385
