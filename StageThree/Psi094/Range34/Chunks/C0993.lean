import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0993
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6377439232
theorem step0 : Link 6377439232 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6377439232 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6377439232 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6377439232 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6377439232 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6377439232 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6377439232 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6377439232 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6377439232 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3041 (select marks 7) ⟨7012083023142852578803,7012086836400829020814,24822603119291,24822618854926,Data.p0993,true⟩) 7014391194497627854278 7014395009253055130361 24822964619876 24822980359607 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3041 ⟨7012083023142852578803,7012086836400829020814,24822603119291,24822618854926,Data.p0993,true⟩) 7014391194497627854278 7014395009253055130361 24822964619876 24822980359607 = true :=
  finish (i:=3041) mask leaf

end Psi094.Range34.Chunks.C0993
