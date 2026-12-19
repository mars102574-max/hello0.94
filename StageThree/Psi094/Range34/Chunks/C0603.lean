import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0603
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5559549952
theorem step0 : Link 5559549952 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5559549952 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5559549952 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5559549952 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5559549952 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5559549952 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5559549952 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5559549952 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5559549952 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2651 (select marks 7) ⟨6112767618160125850622,6112770873948808531436,24671696691085,24671710829280,Data.p0603,true⟩) 6115074909948732939124 6115078167097852169564 24672111363934 24672125506225 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2651 ⟨6112767618160125850622,6112770873948808531436,24671696691085,24671710829280,Data.p0603,true⟩) 6115074909948732939124 6115078167097852169564 24672111363934 24672125506225 = true :=
  finish (i:=2651) mask leaf

end Psi094.Range34.Chunks.C0603
