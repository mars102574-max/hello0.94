import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1096
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6593445888
theorem step0 : Link 6593445888 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6593445888 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6593445888 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6593445888 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6593445888 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6593445888 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6593445888 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6593445888 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6593445888 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3144 (select marks 7) ⟨7249578811952627950881,7249582781591896580943,24859227006527,24859243164050,Data.p1096,true⟩) 7251883216331781079190 7251887187501544035416 24859576665852 24859592827471 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3144 ⟨7249578811952627950881,7249582781591896580943,24859227006527,24859243164050,Data.p1096,true⟩) 7251883216331781079190 7251887187501544035416 24859576665852 24859592827471 = true :=
  finish (i:=3144) mask leaf

end Psi094.Range34.Chunks.C1096
