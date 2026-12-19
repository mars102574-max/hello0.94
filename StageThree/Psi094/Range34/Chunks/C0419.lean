import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0419
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5173673984
theorem step0 : Link 5173673984 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5173673984 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5173673984 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5173673984 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5173673984 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5173673984 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5173673984 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5173673984 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5173673984 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2467 (select marks 7) ⟨5688505154809927224054,5688508165999010770357,24592604778876,24592618163407,Data.p0419,true⟩) 5690808789576766606887 5690811802060582148948 24593050373828 24593063762455 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2467 ⟨5688505154809927224054,5688508165999010770357,24592604778876,24592618163407,Data.p0419,true⟩) 5690808789576766606887 5690811802060582148948 24593050373828 24593063762455 = true :=
  finish (i:=2467) mask leaf

end Psi094.Range34.Chunks.C0419
