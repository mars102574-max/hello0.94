import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0354
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5037359104
theorem step0 : Link 5037359104 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5037359104 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5037359104 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5037359104 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5037359104 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5037359104 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5037359104 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5037359104 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5037359104 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2402 (select marks 7) ⟨5538633658222051078426,5538636585797511372723,24563246754176,24563259872467,Data.p0354,true⟩) 5540935722546502948345 5540938651393486202284 24563704404847 24563717527234 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2402 ⟨5538633658222051078426,5538636585797511372723,24563246754176,24563259872467,Data.p0354,true⟩) 5540935722546502948345 5540938651393486202284 24563704404847 24563717527234 = true :=
  finish (i:=2402) mask leaf

end Psi094.Range34.Chunks.C0354
