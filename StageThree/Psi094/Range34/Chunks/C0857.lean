import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0857
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6092226560
theorem step0 : Link 6092226560 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6092226560 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6092226560 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6092226560 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6092226560 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6092226560 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6092226560 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6092226560 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6092226560 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2905 (select marks 7) ⟨6698475370772110447079,6698478983681535742196,24772297483415,24772312661994,Data.p0857,true⟩) 6700773303784464358716 6700776918136706564137 24772675905163 24772691087838 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2905 ⟨6698475370772110447079,6698478983681535742196,24772297483415,24772312661994,Data.p0857,true⟩) 6700773303784464358716 6700776918136706564137 24772675905163 24772691087838 = true :=
  finish (i:=2905) mask leaf

end Psi094.Range34.Chunks.C0857
