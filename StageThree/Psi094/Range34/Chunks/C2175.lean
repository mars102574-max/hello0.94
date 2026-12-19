import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2175
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8856272896
theorem step0 : Link 8856272896 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8856272896 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8856272896 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8856272896 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8856272896 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8856272896 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8856272896 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8856272896 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8856272896 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8856272896 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8856272896 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4223 (select marks 9) ⟨9737582091666016298760,9737587924931767529665,25183635085373,25183655662480,Data.p2175,true⟩) 9739886200499429374637 9739892035701037352080 25183895414703 25183915995906 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4223 ⟨9737582091666016298760,9737587924931767529665,25183635085373,25183655662480,Data.p2175,true⟩) 9739886200499429374637 9739892035701037352080 25183895414703 25183915995906 = true :=
  finish (i:=4223) mask leaf

end Psi094.Range34.Chunks.C2175
