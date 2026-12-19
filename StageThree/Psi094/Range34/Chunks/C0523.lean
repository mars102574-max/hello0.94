import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0523
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5391777792
theorem step0 : Link 5391777792 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5391777792 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5391777792 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5391777792 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5391777792 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5391777792 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5391777792 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5391777792 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5391777792 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2571 (select marks 7) ⟨5928308571699020353150,5928311719779853155142,24638005655359,24638019465874,Data.p0523,true⟩) 5930611992634553031653 5930615142045806252139 24638433228864 24638447043475 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2571 ⟨5928308571699020353150,5928311719779853155142,24638005655359,24638019465874,Data.p0523,true⟩) 5930611992634553031653 5930615142045806252139 24638433228864 24638447043475 = true :=
  finish (i:=2571) mask leaf

end Psi094.Range34.Chunks.C0523
