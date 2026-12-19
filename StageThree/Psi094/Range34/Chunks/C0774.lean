import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0774
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5918162944
theorem step0 : Link 5918162944 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5918162944 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5918162944 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5918162944 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5918162944 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5918162944 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5918162944 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5918162944 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5918162944 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2822 (select marks 7) ⟨6507078020968748766265,6507081514715410096015,24740425556668,24740440395279,Data.p0774,true⟩) 6509384180744517223097 6509387675910233240620 24740815106572 24740829949279 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2822 ⟨6507078020968748766265,6507081514715410096015,24740425556668,24740440395279,Data.p0774,true⟩) 6509384180744517223097 6509387675910233240620 24740815106572 24740829949279 = true :=
  finish (i:=2822) mask leaf

end Psi094.Range34.Chunks.C0774
