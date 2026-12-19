import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0706
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5775556608
theorem step0 : Link 5775556608 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5775556608 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5775556608 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5775556608 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5775556608 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5775556608 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5775556608 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5775556608 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5775556608 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2754 (select marks 7) ⟨6350305725030096374493,6350309123032364175996,24713607039730,24713621599813,Data.p0706,true⟩) 6352611276044616767224 6352614675442094194596 24714006206470 24714020770649 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2754 ⟨6350305725030096374493,6350309123032364175996,24713607039730,24713621599813,Data.p0706,true⟩) 6352611276044616767224 6352614675442094194596 24714006206470 24714020770649 = true :=
  finish (i:=2754) mask leaf

end Psi094.Range34.Chunks.C0706
