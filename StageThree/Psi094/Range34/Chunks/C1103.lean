import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1103
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6608125952
theorem step0 : Link 6608125952 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6608125952 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6608125952 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6608125952 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6608125952 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6608125952 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6608125952 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6608125952 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6608125952 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3151 (select marks 7) ⟨7265729750704451948052,7265733731077008692156,24861672289877,24861688476072,Data.p1103,true⟩) 7268037999148388965963 7268041981057365366915 24862021172548 24862037362839 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3151 ⟨7265729750704451948052,7265733731077008692156,24861672289877,24861688476072,Data.p1103,true⟩) 7268037999148388965963 7268041981057365366915 24862021172548 24862037362839 = true :=
  finish (i:=3151) mask leaf

end Psi094.Range34.Chunks.C1103
