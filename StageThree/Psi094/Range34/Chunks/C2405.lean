import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2405
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9338617856
theorem step0 : Link 9338617856 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9338617856 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9338617856 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9338617856 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9338617856 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9338617856 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9338617856 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9338617856 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9338617856 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9338617856 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9338617856 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4453 (select marks 9) ⟨10267930621112902304430,10267936904980046501197,25241944079092,25241965598279,Data.p2405,true⟩) 10270237531517126370103 10270243817387104739210 25242190963642 25242212486925 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4453 ⟨10267930621112902304430,10267936904980046501197,25241944079092,25241965598279,Data.p2405,true⟩) 10270237531517126370103 10270243817387104739210 25242190963642 25242212486925 = true :=
  finish (i:=4453) mask leaf

end Psi094.Range34.Chunks.C2405
