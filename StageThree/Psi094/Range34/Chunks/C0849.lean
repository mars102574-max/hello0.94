import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0849
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6075449344
theorem step0 : Link 6075449344 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6075449344 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6075449344 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6075449344 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6075449344 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6075449344 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6075449344 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6075449344 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6075449344 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2897 (select marks 7) ⟨6680025497200046181205,6680029098537096048202,24769265411491,24769280557302,Data.p0849,true⟩) 6682325105769625109647 6682328708547760224282 24769644878067 24769660027974 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2897 ⟨6680025497200046181205,6680029098537096048202,24769265411491,24769280557302,Data.p0849,true⟩) 6682325105769625109647 6682328708547760224282 24769644878067 24769660027974 = true :=
  finish (i:=2897) mask leaf

end Psi094.Range34.Chunks.C0849
