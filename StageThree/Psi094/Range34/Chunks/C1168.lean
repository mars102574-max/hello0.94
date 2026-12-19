import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1168
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6744440832
theorem step0 : Link 6744440832 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6744440832 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6744440832 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6744440832 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6744440832 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6744440832 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6744440832 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6744440832 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6744440832 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3216 (select marks 7) ⟨7415595063765254458548,7415599144978354151087,24884122492527,24884138944962,Data.p1168,true⟩) 7417902546925868320256 7417906629696843299269 24884464324818 24884480781349 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3216 ⟨7415595063765254458548,7415599144978354151087,24884122492527,24884138944962,Data.p1168,true⟩) 7417902546925868320256 7417906629696843299269 24884464324818 24884480781349 = true :=
  finish (i:=3216) mask leaf

end Psi094.Range34.Chunks.C1168
