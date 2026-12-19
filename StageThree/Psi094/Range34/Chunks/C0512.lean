import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0512
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5368709120
theorem step0 : Link 5368709120 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5368709120 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5368709120 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5368709120 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5368709120 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5368709120 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5368709120 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5368709120 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5368709120 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2560 (select marks 7) ⟨5902948945962477350779,5902952079348021792499,24633291339823,24633305105282,Data.p0512,true⟩) 5905253915388027676643 5905257050101089348870 24633720750217 24633734519772 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2560 ⟨5902948945962477350779,5902952079348021792499,24633291339823,24633305105282,Data.p0512,true⟩) 5905253915388027676643 5905257050101089348870 24633720750217 24633734519772 = true :=
  finish (i:=2560) mask leaf

end Psi094.Range34.Chunks.C0512
