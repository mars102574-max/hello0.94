import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0431
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5198839808
theorem step0 : Link 5198839808 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5198839808 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5198839808 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5198839808 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5198839808 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5198839808 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5198839808 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5198839808 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5198839808 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2479 (select marks 7) ⟨5716174064127435424043,5716177090890160197783,24597940036474,24597953470157,Data.p0431,true⟩) 5718482527781788489253 5718485555846098046500 24598383474872 24598396912651 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2479 ⟨5716174064127435424043,5716177090890160197783,24597940036474,24597953470157,Data.p0431,true⟩) 5718482527781788489253 5718485555846098046500 24598383474872 24598396912651 = true :=
  finish (i:=2479) mask leaf

end Psi094.Range34.Chunks.C0431
