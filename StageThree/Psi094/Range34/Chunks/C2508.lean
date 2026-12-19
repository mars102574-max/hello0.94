import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2508
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9554624512
theorem step0 : Link 9554624512 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9554624512 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9554624512 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9554624512 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9554624512 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9554624512 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9554624512 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9554624512 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9554624512 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9554624512 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9554624512 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4556 (select marks 9) ⟨10505406176304156395163,10505412668120239996037,25267086371661,25267108312736,Data.p2508,true⟩) 10507705694296669573394 10507712188131199392715 25267327675312 25267349620483 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4556 ⟨10505406176304156395163,10505412668120239996037,25267086371661,25267108312736,Data.p2508,true⟩) 10507705694296669573394 10507712188131199392715 25267327675312 25267349620483 = true :=
  finish (i:=4556) mask leaf

end Psi094.Range34.Chunks.C2508
