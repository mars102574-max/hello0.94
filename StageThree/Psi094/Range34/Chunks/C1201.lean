import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1201
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6813646848
theorem step0 : Link 6813646848 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6813646848 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6813646848 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6813646848 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6813646848 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6813646848 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6813646848 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6813646848 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6813646848 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3249 (select marks 7) ⟨7491705756137834448025,7491709888930413418227,24895347219900,24895363807503,Data.p1201,true⟩) 7494003276184276584310 7494007410539590595201 24895685580719 24895702172418 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3249 ⟨7491705756137834448025,7491709888930413418227,24895347219900,24895363807503,Data.p1201,true⟩) 7494003276184276584310 7494007410539590595201 24895685580719 24895702172418 = true :=
  finish (i:=3249) mask leaf

end Psi094.Range34.Chunks.C1201
