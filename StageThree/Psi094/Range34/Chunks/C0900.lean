import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0900
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6182404096
theorem step0 : Link 6182404096 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6182404096 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6182404096 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6182404096 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6182404096 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6182404096 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6182404096 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6182404096 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6182404096 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2948 (select marks 7) ⟨6797648922848959273916,6797652598451389433482,24788453142537,24788468497244,Data.p0900,true⟩) 6799950101860220375145 6799953778922055368996 24788826045462 24788841404265 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2948 ⟨6797648922848959273916,6797652598451389433482,24788453142537,24788468497244,Data.p0900,true⟩) 6799950101860220375145 6799953778922055368996 24788826045462 24788841404265 = true :=
  finish (i:=2948) mask leaf

end Psi094.Range34.Chunks.C0900
