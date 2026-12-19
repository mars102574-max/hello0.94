import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2039
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8571060224
theorem step0 : Link 8571060224 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8571060224 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8571060224 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8571060224 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8571060224 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8571060224 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8571060224 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8571060224 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8571060224 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8571060224 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8571060224 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4087 (select marks 9) ⟨9424009759242095136456,9424015335127993678912,25147643387392,25147663407443,Data.p2039,true⟩) 9426317960581568614304 9426323538337278199341 25147912378538 25147932402685 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4087 ⟨9424009759242095136456,9424015335127993678912,25147643387392,25147663407443,Data.p2039,true⟩) 9426317960581568614304 9426323538337278199341 25147912378538 25147932402685 = true :=
  finish (i:=4087) mask leaf

end Psi094.Range34.Chunks.C2039
