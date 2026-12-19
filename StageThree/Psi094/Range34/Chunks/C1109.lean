import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1109
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6620708864
theorem step0 : Link 6620708864 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6620708864 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6620708864 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6620708864 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6620708864 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6620708864 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6620708864 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6620708864 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6620708864 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3157 (select marks 7) ⟨7279566309257821852752,7279570298974290662962,24863763927285,24863780138056,Data.p1109,true⟩) 7281872364893713737773 7281876356147270047928 24864112146992 24864128361859 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3157 ⟨7279566309257821852752,7279570298974290662962,24863763927285,24863780138056,Data.p1109,true⟩) 7281872364893713737773 7281876356147270047928 24864112146992 24864128361859 = true :=
  finish (i:=3157) mask leaf

end Psi094.Range34.Chunks.C1109
