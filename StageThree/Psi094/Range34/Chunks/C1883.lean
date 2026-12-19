import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1883
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8243904512
theorem step0 : Link 8243904512 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8243904512 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8243904512 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8243904512 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8243904512 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8243904512 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8243904512 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8243904512 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8243904512 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8243904512 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8243904512 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3931 (select marks 9) ⟨9064280287853323120934,9064285575985244138747,25104853693770,25104873074845,Data.p1883,true⟩) 9066587599956755730835 9066592889901276550261 25105133358455 25105152743626 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3931 ⟨9064280287853323120934,9064285575985244138747,25104853693770,25104873074845,Data.p1883,true⟩) 9066587599956755730835 9066592889901276550261 25105133358455 25105152743626 = true :=
  finish (i:=3931) mask leaf

end Psi094.Range34.Chunks.C1883
