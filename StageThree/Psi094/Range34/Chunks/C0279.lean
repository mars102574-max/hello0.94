import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0279
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4880072704
theorem step0 : Link 4880072704 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4880072704 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4880072704 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4880072704 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4880072704 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4880072704 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4880072704 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4880072704 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4880072704 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2327 (select marks 7) ⟨5365692299348178908540,5365695132221257681031,24528368407777,24528381218868,Data.p0279,true⟩) 5368003764633923398232 5368006598757926661932 24528840805601 24528853620788 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2327 ⟨5365692299348178908540,5365695132221257681031,24528368407777,24528381218868,Data.p0279,true⟩) 5368003764633923398232 5368006598757926661932 24528840805601 24528853620788 = true :=
  finish (i:=2327) mask leaf

end Psi094.Range34.Chunks.C0279
