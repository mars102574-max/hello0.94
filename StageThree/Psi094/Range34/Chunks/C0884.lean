import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0884
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6148849664
theorem step0 : Link 6148849664 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6148849664 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6148849664 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6148849664 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6148849664 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6148849664 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6148849664 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6148849664 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6148849664 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2932 (select marks 7) ⟨6760752437917407463186,6760756090159062271267,24782469430973,24782484720144,Data.p0884,true⟩) 6763059071286882412802 6763062724986242710943 24782844368511 24782859661778 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2932 ⟨6760752437917407463186,6760756090159062271267,24782469430973,24782484720144,Data.p0884,true⟩) 6763059071286882412802 6763062724986242710943 24782844368511 24782859661778 = true :=
  finish (i:=2932) mask leaf

end Psi094.Range34.Chunks.C0884
