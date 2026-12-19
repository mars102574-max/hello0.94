import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0579
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5509218304
theorem step0 : Link 5509218304 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5509218304 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5509218304 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5509218304 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5509218304 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5509218304 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5509218304 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5509218304 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5509218304 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2627 (select marks 7) ⟨6057429541664732244037,6057432764930233686926,24661697333877,24661711373768,Data.p0579,true⟩) 6059733814557296603459 6059737039173060022932 24662115794436 24662129838423 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2627 ⟨6057429541664732244037,6057432764930233686926,24661697333877,24661711373768,Data.p0579,true⟩) 6059733814557296603459 6059737039173060022932 24662115794436 24662129838423 = true :=
  finish (i:=2627) mask leaf

end Psi094.Range34.Chunks.C0579
