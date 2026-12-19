import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0795
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5962203136
theorem step0 : Link 5962203136 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5962203136 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5962203136 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5962203136 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5962203136 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5962203136 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5962203136 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5962203136 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5962203136 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2843 (select marks 7) ⟨6555499748194734575161,6555503271906355057194,24748577260685,24748592185312,Data.p0795,true⟩) 6557804477455683677486 6557808002592516075165 24748963933641 24748978862364 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2843 ⟨6555499748194734575161,6555503271906355057194,24748577260685,24748592185312,Data.p0795,true⟩) 6557804477455683677486 6557808002592516075165 24748963933641 24748978862364 = true :=
  finish (i:=2843) mask leaf

end Psi094.Range34.Chunks.C0795
