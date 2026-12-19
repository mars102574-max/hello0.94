import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0429
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5194645504
theorem step0 : Link 5194645504 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5194645504 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5194645504 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5194645504 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5194645504 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5194645504 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5194645504 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5194645504 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5194645504 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2477 (select marks 7) ⟨5711565083790278773046,5711568107955348173223,24597052622785,24597066048276,Data.p0429,true⟩) 5713871680851192050016 5713874706316083779678 24597496419160 24597509848747 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2477 ⟨5711565083790278773046,5711568107955348173223,24597052622785,24597066048276,Data.p0429,true⟩) 5713871680851192050016 5713874706316083779678 24597496419160 24597509848747 = true :=
  finish (i:=2477) mask leaf

end Psi094.Range34.Chunks.C0429
