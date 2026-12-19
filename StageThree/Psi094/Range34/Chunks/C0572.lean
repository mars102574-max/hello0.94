import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0572
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5494538240
theorem step0 : Link 5494538240 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5494538240 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5494538240 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5494538240 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5494538240 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5494538240 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5494538240 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5494538240 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5494538240 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2620 (select marks 7) ⟨6041297151004837699281,6041300364826275106624,24658763642095,24658777653314,Data.p0572,true⟩) 6043599127813672329907 6043602342981608304694 24659183220473 24659197235788 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2620 ⟨6041297151004837699281,6041300364826275106624,24658763642095,24658777653314,Data.p0572,true⟩) 6043599127813672329907 6043602342981608304694 24659183220473 24659197235788 = true :=
  finish (i:=2620) mask leaf

end Psi094.Range34.Chunks.C0572
