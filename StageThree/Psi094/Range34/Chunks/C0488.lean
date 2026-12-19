import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0488
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5318377472
theorem step0 : Link 5318377472 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5318377472 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5318377472 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5318377472 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5318377472 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5318377472 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5318377472 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5318377472 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5318377472 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2536 (select marks 7) ⟨5847612837368442817873,5847615938919010082211,24622934855257,24622948522412,Data.p0488,true⟩) 5849917515075714132569 5849920617945388005217 24623368328690 24623381999941 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2536 ⟨5847612837368442817873,5847615938919010082211,24622934855257,24622948522412,Data.p0488,true⟩) 5849917515075714132569 5849920617945388005217 24623368328690 24623381999941 = true :=
  finish (i:=2536) mask leaf

end Psi094.Range34.Chunks.C0488
