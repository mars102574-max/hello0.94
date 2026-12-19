import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0540
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5427429376
theorem step0 : Link 5427429376 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5427429376 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5427429376 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5427429376 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5427429376 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5427429376 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5427429376 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5427429376 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5427429376 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2588 (select marks 7) ⟨5967502006739370852514,5967505177504997646807,24645251887811,24645265767958,Data.p0540,true⟩) 5969805236270312848921 5969808408372234336381 24645676653205 24645690537448 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2588 ⟨5967502006739370852514,5967505177504997646807,24645251887811,24645265767958,Data.p0540,true⟩) 5969805236270312848921 5969808408372234336381 24645676653205 24645690537448 = true :=
  finish (i:=2588) mask leaf

end Psi094.Range34.Chunks.C0540
