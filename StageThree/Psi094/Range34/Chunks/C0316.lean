import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0316
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4957667328
theorem step0 : Link 4957667328 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4957667328 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4957667328 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4957667328 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4957667328 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4957667328 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4957667328 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4957667328 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4957667328 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2364 (select marks 7) ⟨5451009753108348687291,5451012632485093866829,24545713349235,24545726311878,Data.p0316,true⟩) 5453320373426927678168 5453323254066846670269 24546178354872 24546191321611 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2364 ⟨5451009753108348687291,5451012632485093866829,24545713349235,24545726311878,Data.p0316,true⟩) 5453320373426927678168 5453323254066846670269 24546178354872 24546191321611 = true :=
  finish (i:=2364) mask leaf

end Psi094.Range34.Chunks.C0316
