import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0943
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6272581632
theorem step0 : Link 6272581632 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6272581632 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6272581632 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6272581632 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6272581632 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6272581632 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6272581632 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6272581632 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6272581632 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2991 (select marks 7) ⟨6896788371918702698197,6896792110731176632897,24804374848919,24804390379754,Data.p0943,true⟩) 6899098705721153375561 6899102446014326530428 24804742391675 24804757926606 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2991 ⟨6896788371918702698197,6896792110731176632897,24804374848919,24804390379754,Data.p0943,true⟩) 6899098705721153375561 6899102446014326530428 24804742391675 24804757926606 = true :=
  finish (i:=2991) mask leaf

end Psi094.Range34.Chunks.C0943
