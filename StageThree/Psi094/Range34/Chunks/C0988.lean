import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0988
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6366953472
theorem step0 : Link 6366953472 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6366953472 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6366953472 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6366953472 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6366953472 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6366953472 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6366953472 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6366953472 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6366953472 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3036 (select marks 7) ⟨7000548491743801438684,7000552297524528121876,24820793831359,24820809546514,Data.p0988,true⟩) 7002857897302699677515 7002861704579304301340 24821155927206 24821171646457 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3036 ⟨7000548491743801438684,7000552297524528121876,24820793831359,24820809546514,Data.p0988,true⟩) 7002857897302699677515 7002861704579304301340 24821155927206 24821171646457 = true :=
  finish (i:=3036) mask leaf

end Psi094.Range34.Chunks.C0988
