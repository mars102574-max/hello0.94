import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0628
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5611978752
theorem step0 : Link 5611978752 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5611978752 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5611978752 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5611978752 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5611978752 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5611978752 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5611978752 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5611978752 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5611978752 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2676 (select marks 7) ⟨6170428184885178409389,6170431474861290641026,24682016881466,24682031122061,Data.p0628,true⟩) 6172739637980981946137 6172742929328574189964 24682427681011 24682441925702 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2676 ⟨6170428184885178409389,6170431474861290641026,24682016881466,24682031122061,Data.p0628,true⟩) 6172739637980981946137 6172742929328574189964 24682427681011 24682441925702 = true :=
  finish (i:=2676) mask leaf

end Psi094.Range34.Chunks.C0628
