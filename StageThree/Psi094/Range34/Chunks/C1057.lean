import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1057
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6511656960
theorem step0 : Link 6511656960 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6511656960 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6511656960 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6511656960 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6511656960 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6511656960 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6511656960 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6511656960 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6511656960 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3105 (select marks 7) ⟨7159626261867051781848,7159630171769623057583,24845502825058,24845518822837,Data.p1057,true⟩) 7161941146271890738752 7161945057698168017553 24845856875567 24845872877442 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3105 ⟨7159626261867051781848,7159630171769623057583,24845502825058,24845518822837,Data.p1057,true⟩) 7161941146271890738752 7161945057698168017553 24845856875567 24845872877442 = true :=
  finish (i:=3105) mask leaf

end Psi094.Range34.Chunks.C1057
