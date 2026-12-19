import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1033
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6461325312
theorem step0 : Link 6461325312 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6461325312 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6461325312 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6461325312 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6461325312 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6461325312 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6461325312 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6461325312 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6461325312 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3081 (select marks 7) ⟨7104278797562664574940,7104282671010148570215,24836971229319,24836987128794,Data.p1033,true⟩) 7106584914442437233281 7106588789399439234135 24837328037343 24837343940914 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3081 ⟨7104278797562664574940,7104282671010148570215,24836971229319,24836987128794,Data.p1033,true⟩) 7106584914442437233281 7106588789399439234135 24837328037343 24837343940914 = true :=
  finish (i:=3081) mask leaf

end Psi094.Range34.Chunks.C1033
