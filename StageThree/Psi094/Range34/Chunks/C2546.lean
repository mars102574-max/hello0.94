import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2546
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9634316288
theorem step0 : Link 9634316288 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9634316288 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9634316288 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9634316288 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9634316288 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9634316288 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9634316288 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9634316288 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9634316288 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9634316288 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9634316288 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4594 (select marks 9) ⟨10593050265472340183293,10593056835024353858268,25276218883446,25276240980169,Data.p2546,true⟩) 10595357337995513298836 10595363909585901196307 25276458191310 25276480292129 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4594 ⟨10593050265472340183293,10593056835024353858268,25276218883446,25276240980169,Data.p2546,true⟩) 10595357337995513298836 10595363909585901196307 25276458191310 25276480292129 = true :=
  finish (i:=4594) mask leaf

end Psi094.Range34.Chunks.C2546
