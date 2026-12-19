import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2706
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9969860608
theorem step0 : Link 9969860608 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9969860608 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9969860608 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9969860608 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9969860608 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9969860608 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9969860608 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9969860608 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9969860608 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9969860608 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9969860608 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4754 (select marks 9) ⟨10962025893730759327601,10962032796562758027907,25313860549357,25313883301440,Data.p2706,true⟩) 10964334616954183475232 10964341521902704881763 25314091803870 25314114560049 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4754 ⟨10962025893730759327601,10962032796562758027907,25313860549357,25313883301440,Data.p2706,true⟩) 10964334616954183475232 10964341521902704881763 25314091803870 25314114560049 = true :=
  finish (i:=4754) mask leaf

end Psi094.Range34.Chunks.C2706
