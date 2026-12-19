import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0386
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5104467968
theorem step0 : Link 5104467968 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5104467968 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5104467968 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5104467968 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5104467968 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5104467968 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5104467968 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5104467968 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5104467968 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2434 (select marks 7) ⟨5612401879120749468398,5612404847670724247645,24577797909955,24577811159318,Data.p0386,true⟩) 5614714535919346797020 5614717505757718135351 24578249545046 24578262798505 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2434 ⟨5612401879120749468398,5612404847670724247645,24577797909955,24577811159318,Data.p0386,true⟩) 5614714535919346797020 5614717505757718135351 24578249545046 24578262798505 = true :=
  finish (i:=2434) mask leaf

end Psi094.Range34.Chunks.C0386
