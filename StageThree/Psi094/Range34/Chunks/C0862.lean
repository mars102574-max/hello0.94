import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0862
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6102712320
theorem step0 : Link 6102712320 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6102712320 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6102712320 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6102712320 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6102712320 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6102712320 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6102712320 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6102712320 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6102712320 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2910 (select marks 7) ⟨6709999202207841244185,6710002822355559943262,24774188291054,24774203490113,Data.p0862,true⟩) 6712305165846986868543 6712308787445380251606 24774566062699 24774581265854 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2910 ⟨6709999202207841244185,6710002822355559943262,24774188291054,24774203490113,Data.p0862,true⟩) 6712305165846986868543 6712308787445380251606 24774566062699 24774581265854 = true :=
  finish (i:=2910) mask leaf

end Psi094.Range34.Chunks.C0862
