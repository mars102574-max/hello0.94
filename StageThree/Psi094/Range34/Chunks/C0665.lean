import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0665
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5689573376
theorem step0 : Link 5689573376 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5689573376 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5689573376 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5689573376 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5689573376 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5689573376 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5689573376 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5689573376 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5689573376 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2713 (select marks 7) ⟨6255775314394989534530,6255778655325895796035,24697115163717,24697129555864,Data.p0665,true⟩) 6258083056449565617102 6258086398762726045314 24697520361764 24697534758007 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2713 ⟨6255775314394989534530,6255778655325895796035,24697115163717,24697129555864,Data.p0665,true⟩) 6258083056449565617102 6258086398762726045314 24697520361764 24697534758007 = true :=
  finish (i:=2713) mask leaf

end Psi094.Range34.Chunks.C0665
