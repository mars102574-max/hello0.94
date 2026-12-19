import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2531
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9602859008
theorem step0 : Link 9602859008 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9602859008 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9602859008 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9602859008 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9602859008 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9602859008 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9602859008 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9602859008 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9602859008 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9602859008 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9602859008 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4579 (select marks 9) ⟨10558451010440841521151,10558457549281772941305,25272623001033,25272645036316,Data.p2531,true⟩) 10560758689869784101818 10560765230744375609486 25272863092732 25272885132111 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4579 ⟨10558451010440841521151,10558457549281772941305,25272623001033,25272645036316,Data.p2531,true⟩) 10560758689869784101818 10560765230744375609486 25272863092732 25272885132111 = true :=
  finish (i:=4579) mask leaf

end Psi094.Range34.Chunks.C2531
