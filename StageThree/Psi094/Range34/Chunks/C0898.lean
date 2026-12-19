import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0898
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6178209792
theorem step0 : Link 6178209792 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6178209792 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6178209792 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6178209792 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6178209792 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6178209792 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6178209792 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6178209792 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6178209792 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2946 (select marks 7) ⟨6793029614627063192548,6793033287300123000670,24787706957054,24787722303569,Data.p0898,true⟩) 6795344221352620060898 6795347895493329617762 24788080113097 24788095463708 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2946 ⟨6793029614627063192548,6793033287300123000670,24787706957054,24787722303569,Data.p0898,true⟩) 6795344221352620060898 6795347895493329617762 24788080113097 24788095463708 = true :=
  finish (i:=2946) mask leaf

end Psi094.Range34.Chunks.C0898
