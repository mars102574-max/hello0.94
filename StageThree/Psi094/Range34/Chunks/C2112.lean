import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2112
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8724152320
theorem step0 : Link 8724152320 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8724152320 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8724152320 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8724152320 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8724152320 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8724152320 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8724152320 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8724152320 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8724152320 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8724152320 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8724152320 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4160 (select marks 9) ⟨9592317599391594116562,9592323312643878461730,25167108813444,25167129132503,Data.p2112,true⟩) 9594621849031396288415 9594627564176840527254 25167373084832 25167393407987 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4160 ⟨9592317599391594116562,9592323312643878461730,25167108813444,25167129132503,Data.p2112,true⟩) 9594621849031396288415 9594627564176840527254 25167373084832 25167393407987 = true :=
  finish (i:=4160) mask leaf

end Psi094.Range34.Chunks.C2112
