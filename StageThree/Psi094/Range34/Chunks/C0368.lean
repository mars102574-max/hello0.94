import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0368
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5066719232
theorem step0 : Link 5066719232 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5066719232 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5066719232 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5066719232 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5066719232 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5066719232 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5066719232 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5066719232 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5066719232 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2416 (select marks 7) ⟨5570898760122961668869,5570901705550944281773,24569636593494,24569649769129,Data.p0368,true⟩) 5573205882657955915431 5573208829365061731150 24570091592740 24570104772471 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2416 ⟨5570898760122961668869,5570901705550944281773,24569636593494,24569649769129,Data.p0368,true⟩) 5573205882657955915431 5573208829365061731150 24570091592740 24570104772471 = true :=
  finish (i:=2416) mask leaf

end Psi094.Range34.Chunks.C0368
