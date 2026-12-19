import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0259
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4838129664
theorem step0 : Link 4838129664 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4838129664 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4838129664 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4838129664 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4838129664 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4838129664 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4838129664 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4838129664 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4838129664 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2307 (select marks 7) ⟨5319576169769567794656,5319578977707220805543,24518877576914,24518890306085,Data.p0259,true⟩) 5321886888038253408258 5321889697219566247949 24519354069211 24519366802478 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2307 ⟨5319576169769567794656,5319578977707220805543,24518877576914,24518890306085,Data.p0259,true⟩) 5321886888038253408258 5321889697219566247949 24519354069211 24519366802478 = true :=
  finish (i:=2307) mask leaf

end Psi094.Range34.Chunks.C0259
