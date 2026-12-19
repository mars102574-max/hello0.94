import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2691
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9938403328
theorem step0 : Link 9938403328 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9938403328 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9938403328 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9938403328 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9938403328 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9938403328 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9938403328 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9938403328 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9938403328 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9938403328 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9938403328 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4739 (select marks 9) ⟨10927429738259944086502,10927436609400216415612,25310385882222,25310408572865,Data.p2691,true⟩) 10929739802439142042799 10929746675671230577787 25310617868637 25310640563376 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4739 ⟨10927429738259944086502,10927436609400216415612,25310385882222,25310408572865,Data.p2691,true⟩) 10929739802439142042799 10929746675671230577787 25310617868637 25310640563376 = true :=
  finish (i:=4739) mask leaf

end Psi094.Range34.Chunks.C2691
