import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2334
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9189720064
theorem step0 : Link 9189720064 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9189720064 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9189720064 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9189720064 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9189720064 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9189720064 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9189720064 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9189720064 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9189720064 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9189720064 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9189720064 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4382 (select marks 9) ⟨10104160093210599035318,10104166235918568712495,25224272044712,25224293273083,Data.p2334,true⟩) 10106469134540348572470 10106475279239393544657 25224522929033 25224544161500 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4382 ⟨10104160093210599035318,10104166235918568712495,25224272044712,25224293273083,Data.p2334,true⟩) 10106469134540348572470 10106475279239393544657 25224522929033 25224544161500 = true :=
  finish (i:=4382) mask leaf

end Psi094.Range34.Chunks.C2334
