import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0594
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5540675584
theorem step0 : Link 5540675584 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5540675584 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5540675584 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5540675584 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5540675584 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5540675584 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5540675584 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5540675584 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5540675584 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2642 (select marks 7) ⟨6092006797902311731320,6092010041466043699663,24667957580934,24667971682265,Data.p0594,true⟩) 6094313271397255704751 6094316516317819437764 24668373666109 24668387771536 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2642 ⟨6092006797902311731320,6092010041466043699663,24667957580934,24667971682265,Data.p0594,true⟩) 6094313271397255704751 6094316516317819437764 24668373666109 24668387771536 = true :=
  finish (i:=2642) mask leaf

end Psi094.Range34.Chunks.C0594
