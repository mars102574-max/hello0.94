import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2629
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9808379904
theorem step0 : Link 9808379904 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9808379904 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9808379904 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9808379904 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9808379904 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9808379904 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9808379904 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9808379904 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9808379904 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9808379904 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9808379904 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4677 (select marks 9) ⟨10784477864711236901139,10784484605996345292841,25295906280303,25295928716994,Data.p2629,true⟩) 10786780979122717844287 10786787722490461970989 25296141341719 25296163782506 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4677 ⟨10784477864711236901139,10784484605996345292841,25295906280303,25295928716994,Data.p2629,true⟩) 10786780979122717844287 10786787722490461970989 25296141341719 25296163782506 = true :=
  finish (i:=4677) mask leaf

end Psi094.Range34.Chunks.C2629
