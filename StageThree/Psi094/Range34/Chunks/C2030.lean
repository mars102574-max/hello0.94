import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2030
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8552185856
theorem step0 : Link 8552185856 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8552185856 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8552185856 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8552185856 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8552185856 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8552185856 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8552185856 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8552185856 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8552185856 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8552185856 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8552185856 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4078 (select marks 9) ⟨9403245696984066976897,9403251256073742726949,25145219501102,25145239484289,Data.p2030,true⟩) 9405558516357940747450 9405564077325729489740 25145489085832 25145509073115 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4078 ⟨9403245696984066976897,9403251256073742726949,25145219501102,25145239484289,Data.p2030,true⟩) 9405558516357940747450 9405564077325729489740 25145489085832 25145509073115 = true :=
  finish (i:=4078) mask leaf

end Psi094.Range34.Chunks.C2030
