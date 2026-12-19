import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0792
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5955911680
theorem step0 : Link 5955911680 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5955911680 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5955911680 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5955911680 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5955911680 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5955911680 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5955911680 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5955911680 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5955911680 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2840 (select marks 7) ⟨6548581433420100689095,6548584952854811758784,24747416425233,24747431337572,Data.p0792,true⟩) 6550890335912692862252 6550893856774154036677 24747803506577 24747818423012 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2840 ⟨6548581433420100689095,6548584952854811758784,24747416425233,24747431337572,Data.p0792,true⟩) 6550890335912692862252 6550893856774154036677 24747803506577 24747818423012 = true :=
  finish (i:=2840) mask leaf

end Psi094.Range34.Chunks.C0792
