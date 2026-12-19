import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1053
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6503268352
theorem step0 : Link 6503268352 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6503268352 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6503268352 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6503268352 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6503268352 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6503268352 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6503268352 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6503268352 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6503268352 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3101 (select marks 7) ⟨7150398151808208641843,7150402055510794188373,24844085481831,24844101463226,Data.p1053,true⟩) 7152705152747957812695 7152709057967658974405 24844439988964 24844455974455 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3101 ⟨7150398151808208641843,7150402055510794188373,24844085481831,24844101463226,Data.p1053,true⟩) 7152705152747957812695 7152709057967658974405 24844439988964 24844455974455 = true :=
  finish (i:=3101) mask leaf

end Psi094.Range34.Chunks.C1053
