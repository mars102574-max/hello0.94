import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0764
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5897191424
theorem step0 : Link 5897191424 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5897191424 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5897191424 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5897191424 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5897191424 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5897191424 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5897191424 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5897191424 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5897191424 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2812 (select marks 7) ⟨6484030767076278887674,6484034246659878394694,24736522447822,24736537245473,Data.p0764,true⟩) 6486332555762226363016 6486336036758717073214 24736913382800 24736928184547 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2812 ⟨6484030767076278887674,6484034246659878394694,24736522447822,24736537245473,Data.p0764,true⟩) 6486332555762226363016 6486336036758717073214 24736913382800 24736928184547 = true :=
  finish (i:=2812) mask leaf

end Psi094.Range34.Chunks.C0764
