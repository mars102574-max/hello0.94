import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1207
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6826229760
theorem step0 : Link 6826229760 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6826229760 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6826229760 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6826229760 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6826229760 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6826229760 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6826229760 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6826229760 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6826229760 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6826229760 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6826229760 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3255 (select marks 9) ⟨7505542407394504971880,7505546549608814901538,24897375824657,24897392436836,Data.p1207,true⟩) 7507852115270538049889 7507856259057987051330 24897713561862 24897730178137 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3255 ⟨7505542407394504971880,7505546549608814901538,24897375824657,24897392436836,Data.p1207,true⟩) 7507852115270538049889 7507856259057987051330 24897713561862 24897730178137 = true :=
  finish (i:=3255) mask leaf

end Psi094.Range34.Chunks.C1207
