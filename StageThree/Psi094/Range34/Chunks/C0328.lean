import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0328
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4982833152
theorem step0 : Link 4982833152 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4982833152 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4982833152 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4982833152 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4982833152 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4982833152 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4982833152 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4982833152 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4982833152 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2376 (select marks 7) ⟨5478674952899566276538,5478677847423009450424,24551280479044,24551293490839,Data.p0328,true⟩) 5480978326609028332442 5480981222395792660389 24551743136642 24551756152533 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2376 ⟨5478674952899566276538,5478677847423009450424,24551280479044,24551293490839,Data.p0328,true⟩) 5480978326609028332442 5480981222395792660389 24551743136642 24551756152533 = true :=
  finish (i:=2376) mask leaf

end Psi094.Range34.Chunks.C0328
