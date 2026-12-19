import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1659
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7774142464
theorem step0 : Link 7774142464 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7774142464 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7774142464 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7774142464 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7774142464 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7774142464 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7774142464 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7774142464 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7774142464 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7774142464 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7774142464 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3707 (select marks 9) ⟨8547708034962629125288,8547712924718954964972,25040344897678,25040363361249,Data.p1659,true⟩) 8550021037837667495966 8550025929330329934247 25040641459318 25040659926985 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3707 ⟨8547708034962629125288,8547712924718954964972,25040344897678,25040363361249,Data.p1659,true⟩) 8550021037837667495966 8550025929330329934247 25040641459318 25040659926985 = true :=
  finish (i:=3707) mask leaf

end Psi094.Range34.Chunks.C1659
