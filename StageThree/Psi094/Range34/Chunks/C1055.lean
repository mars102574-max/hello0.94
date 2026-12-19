import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1055
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6507462656
theorem step0 : Link 6507462656 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6507462656 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6507462656 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6507462656 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6507462656 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6507462656 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6507462656 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6507462656 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6507462656 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3103 (select marks 7) ⟨7155011192820328282658,7155015099556862975982,24844794381829,24844810371416,Data.p1055,true⟩) 7157322106375777768210 7157326014761276136680 24845148660504 24845164654187 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3103 ⟨7155011192820328282658,7155015099556862975982,24844794381829,24844810371416,Data.p1055,true⟩) 7157322106375777768210 7157326014761276136680 24845148660504 24845164654187 = true :=
  finish (i:=3103) mask leaf

end Psi094.Range34.Chunks.C1055
