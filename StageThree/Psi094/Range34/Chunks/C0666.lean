import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0666
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5691670528
theorem step0 : Link 5691670528 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5691670528 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5691670528 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5691670528 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5691670528 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5691670528 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5691670528 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5691670528 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5691670528 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2714 (select marks 7) ⟨6258083056449565617102,6258086398762726045314,24697520361764,24697534758007,Data.p0666,true⟩) 6260388490074694565446 6260391833768801588513 24697925410534 24697939810873 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2714 ⟨6258083056449565617102,6258086398762726045314,24697520361764,24697534758007,Data.p0666,true⟩) 6260388490074694565446 6260391833768801588513 24697925410534 24697939810873 = true :=
  finish (i:=2714) mask leaf

end Psi094.Range34.Chunks.C0666
