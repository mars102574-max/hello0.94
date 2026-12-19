import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1110
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6622806016
theorem step0 : Link 6622806016 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6622806016 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6622806016 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6622806016 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6622806016 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6622806016 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6622806016 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6622806016 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6622806016 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3158 (select marks 7) ⟨7281872364893713737773,7281876356147270047928,24864112146992,24864128361859,Data.p1110,true⟩) 7284180790062864590304 7284184782853576921057 24864460256448 24864476475411 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3158 ⟨7281872364893713737773,7281876356147270047928,24864112146992,24864128361859,Data.p1110,true⟩) 7284180790062864590304 7284184782853576921057 24864460256448 24864476475411 = true :=
  finish (i:=3158) mask leaf

end Psi094.Range34.Chunks.C1110
