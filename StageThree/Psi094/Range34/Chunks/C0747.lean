import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0747
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5861539840
theorem step0 : Link 5861539840 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5861539840 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5861539840 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5861539840 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5861539840 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5861539840 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5861539840 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5861539840 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5861539840 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2795 (select marks 7) ⟨6444835243595542384237,6444838699172801136059,24729855197543,24729869925562,Data.p0747,true⟩) 6447135150785309701033 6447138607768405971950 24730248509893 24730263242008 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2795 ⟨6444835243595542384237,6444838699172801136059,24729855197543,24729869925562,Data.p0747,true⟩) 6447135150785309701033 6447138607768405971950 24730248509893 24730263242008 = true :=
  finish (i:=2795) mask leaf

end Psi094.Range34.Chunks.C0747
