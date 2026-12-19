import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0385
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5102370816
theorem step0 : Link 5102370816 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5102370816 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5102370816 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5102370816 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5102370816 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5102370816 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5102370816 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5102370816 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5102370816 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2433 (select marks 7) ⟨5610094487510307152166,5610097454775151001548,24577346089270,24577359334537,Data.p0385,true⟩) 5612401879120749468398 5612404847670724247645 24577797909955 24577811159318 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2433 ⟨5610094487510307152166,5610097454775151001548,24577346089270,24577359334537,Data.p0385,true⟩) 5612401879120749468398 5612404847670724247645 24577797909955 24577811159318 = true :=
  finish (i:=2433) mask leaf

end Psi094.Range34.Chunks.C0385
