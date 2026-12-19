import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1025
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6444548096
theorem step0 : Link 6444548096 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6444548096 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6444548096 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6444548096 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6444548096 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6444548096 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6444548096 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6444548096 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6444548096 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3073 (select marks 7) ⟨7085838312427883491807,7085842173693972610968,24834112588974,24834128455681,Data.p1025,true⟩) 7088147959430172526563 7088151822328670912189 24834470325738 24834486196541 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3073 ⟨7085838312427883491807,7085842173693972610968,24834112588974,24834128455681,Data.p1025,true⟩) 7088147959430172526563 7088151822328670912189 24834470325738 24834486196541 = true :=
  finish (i:=3073) mask leaf

end Psi094.Range34.Chunks.C1025
