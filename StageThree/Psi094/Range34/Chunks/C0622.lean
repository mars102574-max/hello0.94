import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0622
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5599395840
theorem step0 : Link 5599395840 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5599395840 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5599395840 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5599395840 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5599395840 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5599395840 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5599395840 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5599395840 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5599395840 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2670 (select marks 7) ⟨6156591685344350641977,6156594967037184245373,24679548855771,24679563071790,Data.p0622,true⟩) 6158898403277894542161 6158901686337422698791 24679960578294 24679974798409 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2670 ⟨6156591685344350641977,6156594967037184245373,24679548855771,24679563071790,Data.p0622,true⟩) 6158898403277894542161 6158901686337422698791 24679960578294 24679974798409 = true :=
  finish (i:=2670) mask leaf

end Psi094.Range34.Chunks.C0622
