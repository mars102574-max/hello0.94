import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0842
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6060769280
theorem step0 : Link 6060769280 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6060769280 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6060769280 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6060769280 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6060769280 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6060769280 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6060769280 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6060769280 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6060769280 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2890 (select marks 7) ⟨6663872939466651932282,6663876530691573803030,24766605472145,24766620589284,Data.p0842,true⟩) 6666182653646793664065 6666186246316687329895 24766985857690 24767000978925 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2890 ⟨6663872939466651932282,6663876530691573803030,24766605472145,24766620589284,Data.p0842,true⟩) 6666182653646793664065 6666186246316687329895 24766985857690 24767000978925 = true :=
  finish (i:=2890) mask leaf

end Psi094.Range34.Chunks.C0842
