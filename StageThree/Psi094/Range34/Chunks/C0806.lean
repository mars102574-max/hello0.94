import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0806
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5985271808
theorem step0 : Link 5985271808 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5985271808 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5985271808 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5985271808 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5985271808 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5985271808 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5985271808 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5985271808 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5985271808 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2854 (select marks 7) ⟨6580890256336304417770,6580893795772597186036,24752823202333,24752838172016,Data.p0806,true⟩) 6583199886030234386184 6583203426899162965518 24753208385207 24753223358986 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2854 ⟨6580890256336304417770,6580893795772597186036,24752823202333,24752838172016,Data.p0806,true⟩) 6583199886030234386184 6583203426899162965518 24753208385207 24753223358986 = true :=
  finish (i:=2854) mask leaf

end Psi094.Range34.Chunks.C0806
