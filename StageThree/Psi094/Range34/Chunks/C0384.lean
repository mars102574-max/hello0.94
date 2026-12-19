import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0384
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5100273664
theorem step0 : Link 5100273664 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5100273664 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5100273664 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5100273664 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5100273664 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5100273664 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5100273664 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5100273664 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5100273664 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2432 (select marks 7) ⟨5607788244303426940590,5607791210284123624031,24576894082843,24576907324014,Data.p0384,true⟩) 5610094487510307152166 5610097454775151001548 24577346089270 24577359334537 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2432 ⟨5607788244303426940590,5607791210284123624031,24576894082843,24576907324014,Data.p0384,true⟩) 5610094487510307152166 5610097454775151001548 24577346089270 24577359334537 = true :=
  finish (i:=2432) mask leaf

end Psi094.Range34.Chunks.C0384
