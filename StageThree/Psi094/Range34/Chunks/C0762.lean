import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0762
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5892997120
theorem step0 : Link 5892997120 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5892997120 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5892997120 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5892997120 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5892997120 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5892997120 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5892997120 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5892997120 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5892997120 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2810 (select marks 7) ⟨6479421424031271516857,6479424900786363773075,24735740160615,24735754950074,Data.p0762,true⟩) 6481726640086748599992 6481730118256370064474 24736131373792 24736146167347 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2810 ⟨6479421424031271516857,6479424900786363773075,24735740160615,24735754950074,Data.p0762,true⟩) 6481726640086748599992 6481730118256370064474 24736131373792 24736146167347 = true :=
  finish (i:=2810) mask leaf

end Psi094.Range34.Chunks.C0762
