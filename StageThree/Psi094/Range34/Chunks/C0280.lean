import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0280
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4882169856
theorem step0 : Link 4882169856 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4882169856 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4882169856 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4882169856 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4882169856 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4882169856 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4882169856 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4882169856 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4882169856 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2328 (select marks 7) ⟨5368003764633923398232,5368006598757926661932,24528840805601,24528853620788,Data.p0280,true⟩) 5370311006407333566928 5370313841780318618402 24529313000540 24529325819823 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2328 ⟨5368003764633923398232,5368006598757926661932,24528840805601,24528853620788,Data.p0280,true⟩) 5370311006407333566928 5370313841780318618402 24529313000540 24529325819823 = true :=
  finish (i:=2328) mask leaf

end Psi094.Range34.Chunks.C0280
