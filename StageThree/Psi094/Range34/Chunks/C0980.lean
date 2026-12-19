import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0980
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6350176256
theorem step0 : Link 6350176256 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6350176256 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6350176256 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6350176256 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6350176256 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6350176256 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6350176256 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6350176256 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6350176256 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3028 (select marks 7) ⟨6982111479381881603164,6982115273233556064563,24817892763590,24817908445977,Data.p0980,true⟩) 6984420652262138715881 6984424447608507475062 24818255815950 24818271502433 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3028 ⟨6982111479381881603164,6982115273233556064563,24817892763590,24817908445977,Data.p0980,true⟩) 6984420652262138715881 6984424447608507475062 24818255815950 24818271502433 = true :=
  finish (i:=3028) mask leaf

end Psi094.Range34.Chunks.C0980
