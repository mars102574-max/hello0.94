import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0397
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5127536640
theorem step0 : Link 5127536640 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5127536640 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5127536640 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5127536640 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5127536640 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5127536640 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5127536640 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5127536640 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5127536640 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2445 (select marks 7) ⟨5637772568478919314313,5637775551241707164563,24582755721849,24582769016268,Data.p0397,true⟩) 5640081770743845436934 5640084754796880844014 24583205325449 24583218623964 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2445 ⟨5637772568478919314313,5637775551241707164563,24582755721849,24582769016268,Data.p0397,true⟩) 5640081770743845436934 5640084754796880844014 24583205325449 24583218623964 = true :=
  finish (i:=2445) mask leaf

end Psi094.Range34.Chunks.C0397
