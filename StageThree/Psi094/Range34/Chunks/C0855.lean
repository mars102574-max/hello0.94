import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0855
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6088032256
theorem step0 : Link 6088032256 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6088032256 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6088032256 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6088032256 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6088032256 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6088032256 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6088032256 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6088032256 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6088032256 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2903 (select marks 7) ⟨6693859185581121811135,6693862795592848716563,24771540248966,24771555419353,Data.p0855,true⟩) 6696161507253091818869 6696165118709693460878 24771918931380 24771934105863 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2903 ⟨6693859185581121811135,6693862795592848716563,24771540248966,24771555419353,Data.p0855,true⟩) 6696161507253091818869 6696165118709693460878 24771918931380 24771934105863 = true :=
  finish (i:=2903) mask leaf

end Psi094.Range34.Chunks.C0855
