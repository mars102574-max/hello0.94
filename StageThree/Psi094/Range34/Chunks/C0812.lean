import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0812
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5997854720
theorem step0 : Link 5997854720 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5997854720 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5997854720 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5997854720 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5997854720 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5997854720 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5997854720 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5997854720 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5997854720 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2860 (select marks 7) ⟨6594720502106334329454,6594724050124879845659,24755132278084,24755147272343,Data.p0812,true⟩) 6597026720525328342743 6597030269976199357560 24755516653022 24755531651377 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2860 ⟨6594720502106334329454,6594724050124879845659,24755132278084,24755147272343,Data.p0812,true⟩) 6597026720525328342743 6597030269976199357560 24755516653022 24755531651377 = true :=
  finish (i:=2860) mask leaf

end Psi094.Range34.Chunks.C0812
