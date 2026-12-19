import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1566
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7579107328
theorem step0 : Link 7579107328 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7579107328 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7579107328 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7579107328 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7579107328 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7579107328 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7579107328 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7579107328 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7579107328 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7579107328 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7579107328 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3614 (select marks 9) ⟨8333296103024114092217,8333300832954491307371,25012409035192,25012427117835,Data.p1566,true⟩) 8335600910473733919860 8335605642097916452340 25012713227343 25012731314082 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3614 ⟨8333296103024114092217,8333300832954491307371,25012409035192,25012427117835,Data.p1566,true⟩) 8335600910473733919860 8335605642097916452340 25012713227343 25012731314082 = true :=
  finish (i:=3614) mask leaf

end Psi094.Range34.Chunks.C1566
