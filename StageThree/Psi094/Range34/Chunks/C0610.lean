import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0610
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5574230016
theorem step0 : Link 5574230016 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5574230016 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5574230016 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5574230016 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5574230016 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5574230016 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5574230016 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5574230016 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5574230016 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2658 (select marks 7) ⟨6128908667492511623367,6128911932805077887896,24674596122130,24674610288997,Data.p0610,true⟩) 6131215317395214987662 6131218584070076126430 24675009703110 24675023874073 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2658 ⟨6128908667492511623367,6128911932805077887896,24674596122130,24674610288997,Data.p0610,true⟩) 6131215317395214987662 6131218584070076126430 24675009703110 24675023874073 = true :=
  finish (i:=2658) mask leaf

end Psi094.Range34.Chunks.C0610
