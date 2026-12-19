import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0284
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4890558464
theorem step0 : Link 4890558464 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4890558464 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4890558464 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4890558464 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4890558464 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4890558464 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4890558464 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4890558464 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4890558464 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2332 (select marks 7) ⟨5377224506221255073053,5377227345390064363599,24530728369832,24530741201403,Data.p0284,true⟩) 5379539554641106989674 5379542395064499583914 24531199755002 24531212590669 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2332 ⟨5377224506221255073053,5377227345390064363599,24530728369832,24530741201403,Data.p0284,true⟩) 5379539554641106989674 5379542395064499583914 24531199755002 24531212590669 = true :=
  finish (i:=2332) mask leaf

end Psi094.Range34.Chunks.C0284
