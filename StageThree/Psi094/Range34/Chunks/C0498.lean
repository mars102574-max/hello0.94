import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0498
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5339348992
theorem step0 : Link 5339348992 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5339348992 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5339348992 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5339348992 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5339348992 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5339348992 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5339348992 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5339348992 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5339348992 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2546 (select marks 7) ⟨5870661569314873371198,5870664684141314760775,24627261918436,24627275626551,Data.p0498,true⟩) 5872968240445301822085 5872971356595405734366 24627693689624 24627707401835 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2546 ⟨5870661569314873371198,5870664684141314760775,24627261918436,24627275626551,Data.p0498,true⟩) 5872968240445301822085 5872971356595405734366 24627693689624 24627707401835 = true :=
  finish (i:=2546) mask leaf

end Psi094.Range34.Chunks.C0498
