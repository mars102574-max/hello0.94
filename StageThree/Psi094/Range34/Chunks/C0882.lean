import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0882
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6144655360
theorem step0 : Link 6144655360 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6144655360 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6144655360 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6144655360 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6144655360 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6144655360 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6144655360 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6144655360 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6144655360 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2930 (select marks 7) ⟨6756145805856383695600,6756149455188266137847,24781719172120,24781734453099,Data.p0882,true⟩) 6758442877925408912678 6758446528708260470949 24782094365540 24782109650615 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2930 ⟨6756145805856383695600,6756149455188266137847,24781719172120,24781734453099,Data.p0882,true⟩) 6758442877925408912678 6758446528708260470949 24782094365540 24782109650615 = true :=
  finish (i:=2930) mask leaf

end Psi094.Range34.Chunks.C0882
