import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1102
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6606028800
theorem step0 : Link 6606028800 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6606028800 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6606028800 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6606028800 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6606028800 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6606028800 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6606028800 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6606028800 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6606028800 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3150 (select marks 7) ⟨7263427203099744447223,7263431181940026234356,24861323296467,24861339478566,Data.p1102,true⟩) 7265729750704451948052 7265733731077008692156 24861672289877 24861688476072 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3150 ⟨7263427203099744447223,7263431181940026234356,24861323296467,24861339478566,Data.p1102,true⟩) 7265729750704451948052 7265733731077008692156 24861672289877 24861688476072 = true :=
  finish (i:=3150) mask leaf

end Psi094.Range34.Chunks.C1102
