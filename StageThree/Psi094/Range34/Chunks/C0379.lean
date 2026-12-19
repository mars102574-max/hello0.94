import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0379
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5089787904
theorem step0 : Link 5089787904 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5089787904 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5089787904 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5089787904 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5089787904 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5089787904 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5089787904 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5089787904 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5089787904 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2427 (select marks 7) ⟨5596266836206230576661,5596269795717824037946,24574631259183,24574644479874,Data.p0379,true⟩) 5598573948405705328346 5598576909200208934555 24575084196630 24575097421417 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2427 ⟨5596266836206230576661,5596269795717824037946,24574631259183,24574644479874,Data.p0379,true⟩) 5598573948405705328346 5598576909200208934555 24575084196630 24575097421417 = true :=
  finish (i:=2427) mask leaf

end Psi094.Range34.Chunks.C0379
