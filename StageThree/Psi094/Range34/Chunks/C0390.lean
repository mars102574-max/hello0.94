import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0390
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5112856576
theorem step0 : Link 5112856576 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5112856576 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5112856576 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5112856576 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5112856576 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5112856576 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5112856576 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5112856576 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5112856576 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2438 (select marks 7) ⟨5621632115093812100739,5621635088788101678029,24579603338290,24579616604037,Data.p0390,true⟩) 5623943430145546734464 5623946405128852548399 24580054232539 24580067502382 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2438 ⟨5621632115093812100739,5621635088788101678029,24579603338290,24579616604037,Data.p0390,true⟩) 5623943430145546734464 5623946405128852548399 24580054232539 24580067502382 = true :=
  finish (i:=2438) mask leaf

end Psi094.Range34.Chunks.C0390
