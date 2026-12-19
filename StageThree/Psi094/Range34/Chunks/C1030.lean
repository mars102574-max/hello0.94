import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1030
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6455033856
theorem step0 : Link 6455033856 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6455033856 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6455033856 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6455033856 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6455033856 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6455033856 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6455033856 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6455033856 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6455033856 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3078 (select marks 7) ⟨7097360744937198539109,7097364613858426207647,24835900109976,24835915997163,Data.p1030,true⟩) 7099664899713811407898 7099668770142222493083 24836257265712 24836273156995 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3078 ⟨7097360744937198539109,7097364613858426207647,24835900109976,24835915997163,Data.p1030,true⟩) 7099664899713811407898 7099668770142222493083 24836257265712 24836273156995 = true :=
  finish (i:=3078) mask leaf

end Psi094.Range34.Chunks.C1030
