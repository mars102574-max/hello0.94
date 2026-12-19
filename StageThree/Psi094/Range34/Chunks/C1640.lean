import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1640
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7734296576
theorem step0 : Link 7734296576 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7734296576 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7734296576 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7734296576 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7734296576 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7734296576 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7734296576 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7734296576 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7734296576 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7734296576 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7734296576 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3688 (select marks 9) ⟨8503895892365845636407,8503900749104541913249,25034694974761,25034713360508,Data.p1640,true⟩) 8506199123068246887330 8506203981525421038157 25034993064049 25035011453892 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3688 ⟨8503895892365845636407,8503900749104541913249,25034694974761,25034713360508,Data.p1640,true⟩) 8506199123068246887330 8506203981525421038157 25034993064049 25035011453892 = true :=
  finish (i:=3688) mask leaf

end Psi094.Range34.Chunks.C1640
