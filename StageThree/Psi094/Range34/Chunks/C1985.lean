import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1985
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8457814016
theorem step0 : Link 8457814016 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8457814016 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8457814016 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8457814016 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8457814016 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8457814016 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8457814016 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8457814016 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8457814016 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8457814016 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8457814016 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4033 (select marks 9) ⟨9299469183103743485132,9299474658352412429629,25133019262003,25133039060870,Data.p1985,true⟩) 9301769369476337294830 9301774846576075803413 25133291854402 25133311657365 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4033 ⟨9299469183103743485132,9299474658352412429629,25133019262003,25133039060870,Data.p1985,true⟩) 9301769369476337294830 9301774846576075803413 25133291854402 25133311657365 = true :=
  finish (i:=4033) mask leaf

end Psi094.Range34.Chunks.C1985
