import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2046
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8585740288
theorem step0 : Link 8585740288 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8585740288 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8585740288 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8585740288 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8585740288 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8585740288 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8585740288 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8585740288 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8585740288 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8585740288 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8585740288 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4094 (select marks 9) ⟨9440134830238031624225,9440140419202249160940,25149524944882,25149544993605,Data.p2046,true⟩) 9442444341017295464530 9442449931874362995046 25149793476146 25149813528965 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4094 ⟨9440134830238031624225,9440140419202249160940,25149524944882,25149544993605,Data.p2046,true⟩) 9442444341017295464530 9442449931874362995046 25149793476146 25149813528965 = true :=
  finish (i:=4094) mask leaf

end Psi094.Range34.Chunks.C2046
