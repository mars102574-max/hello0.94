import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2194
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8896118784
theorem step0 : Link 8896118784 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8896118784 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8896118784 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8896118784 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8896118784 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8896118784 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8896118784 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8896118784 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8896118784 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8896118784 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8896118784 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4242 (select marks 9) ⟨9781384558242932596222,9781390427975655169908,25188570833165,25188591488096,Data.p2194,true⟩) 9783687284041528250405 9783693155706276789884 25188829996611 25188850655638 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4242 ⟨9781384558242932596222,9781390427975655169908,25188570833165,25188591488096,Data.p2194,true⟩) 9783687284041528250405 9783693155706276789884 25188829996611 25188850655638 = true :=
  finish (i:=4242) mask leaf

end Psi094.Range34.Chunks.C2194
