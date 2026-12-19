import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0725
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5815402496
theorem step0 : Link 5815402496 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5815402496 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5815402496 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5815402496 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5815402496 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5815402496 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5815402496 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5815402496 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5815402496 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2773 (select marks 7) ⟨6394107895781783470621,6394111320347557249270,24721166537649,24721181175556,Data.p0725,true⟩) 6396417192615845493207 6396420618585724753546 24721562969858 24721577611861 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2773 ⟨6394107895781783470621,6394111320347557249270,24721166537649,24721181175556,Data.p0725,true⟩) 6396417192615845493207 6396420618585724753546 24721562969858 24721577611861 = true :=
  finish (i:=2773) mask leaf

end Psi094.Range34.Chunks.C0725
