import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1971
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8428453888
theorem step0 : Link 8428453888 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8428453888 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8428453888 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8428453888 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8428453888 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8428453888 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8428453888 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8428453888 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8428453888 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8428453888 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8428453888 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4019 (select marks 9) ⟨9267207663357974393519,9267213112777148685905,25129195855177,25129215596700,Data.p1971,true⟩) 9269510477688094034728 9269515928962293517778 25129469397032 25129489142651 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4019 ⟨9267207663357974393519,9267213112777148685905,25129195855177,25129215596700,Data.p1971,true⟩) 9269510477688094034728 9269515928962293517778 25129469397032 25129489142651 = true :=
  finish (i:=4019) mask leaf

end Psi094.Range34.Chunks.C1971
