import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1200
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6811549696
theorem step0 : Link 6811549696 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6811549696 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6811549696 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6811549696 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6811549696 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6811549696 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6811549696 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6811549696 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6811549696 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3248 (select marks 7) ⟨7489406761164769285994,7489410892395198332452,24895008754920,24895025338427,Data.p1200,true⟩) 7491705756137834448025 7491709888930413418227 24895347219900 24895363807503 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3248 ⟨7489406761164769285994,7489410892395198332452,24895008754920,24895025338427,Data.p1200,true⟩) 7491705756137834448025 7491709888930413418227 24895347219900 24895363807503 = true :=
  finish (i:=3248) mask leaf

end Psi094.Range34.Chunks.C1200
