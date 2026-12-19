import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2745
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 10051649536
theorem step0 : Link 10051649536 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 10051649536 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 10051649536 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 10051649536 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 10051649536 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 10051649536 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 10051649536 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 10051649536 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 10051649536 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 10051649536 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 10051649536 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4793 (select marks 9) ⟨11051947619074820211764,11051954604430240105433,25322843626727,25322866538554,Data.p2745,true⟩) 11054255363570427898456 11054262351056130263837 25323072999726 25323095915649 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4793 ⟨11051947619074820211764,11051954604430240105433,25322843626727,25322866538554,Data.p2745,true⟩) 11054255363570427898456 11054262351056130263837 25323072999726 25323095915649 = true :=
  finish (i:=4793) mask leaf

end Psi094.Range34.Chunks.C2745
