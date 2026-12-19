import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1530
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7503609856
theorem step0 : Link 7503609856 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7503609856 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7503609856 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7503609856 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7503609856 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7503609856 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7503609856 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7503609856 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7503609856 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7503609856 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7503609856 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3578 (select marks 9) ⟨8250301410019931478854,8250306079085832416488,25001401687247,25001419622434,Data.p1530,true⟩) 8252615203930041805485 8252619874689610621585 25001708939622 25001726878905 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3578 ⟨8250301410019931478854,8250306079085832416488,25001401687247,25001419622434,Data.p1530,true⟩) 8252615203930041805485 8252619874689610621585 25001708939622 25001726878905 = true :=
  finish (i:=3578) mask leaf

end Psi094.Range34.Chunks.C1530
