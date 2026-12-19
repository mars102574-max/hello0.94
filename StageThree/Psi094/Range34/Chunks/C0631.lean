import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0631
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5618270208
theorem step0 : Link 5618270208 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5618270208 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5618270208 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5618270208 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5618270208 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5618270208 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5618270208 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5618270208 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5618270208 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2679 (select marks 7) ⟨6177352280318557119787,6177355574404166962503,24683248819938,24683263072821,Data.p0631,true⟩) 6179661800015818693905 6179665095472802411742 24683659159548 24683673416527 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2679 ⟨6177352280318557119787,6177355574404166962503,24683248819938,24683263072821,Data.p0631,true⟩) 6179661800015818693905 6179665095472802411742 24683659159548 24683673416527 = true :=
  finish (i:=2679) mask leaf

end Psi094.Range34.Chunks.C0631
