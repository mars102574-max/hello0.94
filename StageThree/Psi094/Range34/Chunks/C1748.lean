import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1748
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7960788992
theorem step0 : Link 7960788992 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7960788992 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7960788992 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7960788992 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7960788992 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7960788992 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7960788992 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7960788992 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7960788992 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7960788992 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7960788992 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3796 (select marks 9) ⟨8752945391575446522879,8752950437233546702688,25066430538878,25066449366993,Data.p1748,true⟩) 8755249260520603925033 8755254307944751272542 25066720148273 25066738980484 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3796 ⟨8752945391575446522879,8752950437233546702688,25066430538878,25066449366993,Data.p1748,true⟩) 8755249260520603925033 8755254307944751272542 25066720148273 25066738980484 = true :=
  finish (i:=3796) mask leaf

end Psi094.Range34.Chunks.C1748
