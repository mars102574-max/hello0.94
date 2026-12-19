import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1572
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7591690240
theorem step0 : Link 7591690240 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7591690240 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7591690240 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7591690240 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7591690240 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7591690240 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7591690240 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7591690240 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7591690240 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7591690240 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7591690240 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3620 (select marks 9) ⟨8347120240077126464126,8347124980191391096419,25014232926989,25014251034208,Data.p1572,true⟩) 8349425503219253603980 8349430245032986916275 25014536615038 25014554726353 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3620 ⟨8347120240077126464126,8347124980191391096419,25014232926989,25014251034208,Data.p1572,true⟩) 8349425503219253603980 8349430245032986916275 25014536615038 25014554726353 = true :=
  finish (i:=3620) mask leaf

end Psi094.Range34.Chunks.C1572
