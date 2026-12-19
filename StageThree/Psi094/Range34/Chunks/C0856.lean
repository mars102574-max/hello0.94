import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0856
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6090129408
theorem step0 : Link 6090129408 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6090129408 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6090129408 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6090129408 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6090129408 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6090129408 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6090129408 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6090129408 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6090129408 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2904 (select marks 7) ⟨6696161507253091818869,6696165118709693460878,24771918931380,24771934105863,Data.p0856,true⟩) 6698475370772110447079 6698478983681535742196 24772297483415 24772312661994 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2904 ⟨6696161507253091818869,6696165118709693460878,24771918931380,24771934105863,Data.p0856,true⟩) 6698475370772110447079 6698478983681535742196 24772297483415 24772312661994 = true :=
  finish (i:=2904) mask leaf

end Psi094.Range34.Chunks.C0856
