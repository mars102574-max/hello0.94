import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2172
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8849981440
theorem step0 : Link 8849981440 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8849981440 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8849981440 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8849981440 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8849981440 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8849981440 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8849981440 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8849981440 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8849981440 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8849981440 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8849981440 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4220 (select marks 9) ⟨9730664204138856016183,9730670031664064866106,25182853727308,25182874292127,Data.p2172,true⟩) 9732972640143688089054 9732978469587390942482 25183114241689 25183134810604 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4220 ⟨9730664204138856016183,9730670031664064866106,25182853727308,25182874292127,Data.p2172,true⟩) 9732972640143688089054 9732978469587390942482 25183114241689 25183134810604 = true :=
  finish (i:=4220) mask leaf

end Psi094.Range34.Chunks.C2172
