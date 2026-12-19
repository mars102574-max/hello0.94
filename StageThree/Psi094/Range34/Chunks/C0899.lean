import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0899
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6180306944
theorem step0 : Link 6180306944 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6180306944 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6180306944 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6180306944 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6180306944 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6180306944 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6180306944 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6180306944 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6180306944 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2947 (select marks 7) ⟨6795344221352620060898,6795347895493329617762,24788080113097,24788095463708,Data.p0899,true⟩) 6797648922848959273916 6797652598451389433482 24788453142537 24788468497244 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2947 ⟨6795344221352620060898,6795347895493329617762,24788080113097,24788095463708,Data.p0899,true⟩) 6797648922848959273916 6797652598451389433482 24788453142537 24788468497244 = true :=
  finish (i:=2947) mask leaf

end Psi094.Range34.Chunks.C0899
