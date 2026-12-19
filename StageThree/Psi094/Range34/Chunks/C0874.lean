import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0874
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6127878144
theorem step0 : Link 6127878144 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6127878144 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6127878144 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6127878144 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6127878144 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6127878144 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6127878144 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6127878144 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6127878144 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2922 (select marks 7) ⟨6737693506447338081805,6737697144030209047171,24778713006685,24778728254896,Data.p0874,true⟩) 6739999220375659093021 6740002859412162997127 24779089227161 24779104479468 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2922 ⟨6737693506447338081805,6737697144030209047171,24778713006685,24778728254896,Data.p0874,true⟩) 6739999220375659093021 6740002859412162997127 24779089227161 24779104479468 = true :=
  finish (i:=2922) mask leaf

end Psi094.Range34.Chunks.C0874
