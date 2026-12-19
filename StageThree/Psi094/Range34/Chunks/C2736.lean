import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2736
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 10032775168
theorem step0 : Link 10032775168 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 10032775168 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 10032775168 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 10032775168 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 10032775168 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 10032775168 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 10032775168 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 10032775168 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 10032775168 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 10032775168 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 10032775168 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4784 (select marks 9) ⟨11031202865025565209716,11031209831291494885430,25320777113570,25320799988533,Data.p2736,true⟩) 11033509205807947023775 11033516174199485468426 25321006918041 25321029797100 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4784 ⟨11031202865025565209716,11031209831291494885430,25320777113570,25320799988533,Data.p2736,true⟩) 11033509205807947023775 11033516174199485468426 25321006918041 25321029797100 = true :=
  finish (i:=4784) mask leaf

end Psi094.Range34.Chunks.C2736
