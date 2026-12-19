import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0627
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5609881600
theorem step0 : Link 5609881600 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5609881600 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5609881600 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5609881600 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5609881600 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5609881600 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5609881600 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5609881600 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5609881600 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2675 (select marks 7) ⟨6168122266134499210550,6168125554662392044426,24681605928376,24681620164875,Data.p0627,true⟩) 6170428184885178409389 6170431474861290641026 24682016881466 24682031122061 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2675 ⟨6168122266134499210550,6168125554662392044426,24681605928376,24681620164875,Data.p0627,true⟩) 6170428184885178409389 6170431474861290641026 24682016881466 24682031122061 = true :=
  finish (i:=2675) mask leaf

end Psi094.Range34.Chunks.C0627
