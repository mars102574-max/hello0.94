import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0263
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4846518272
theorem step0 : Link 4846518272 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4846518272 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4846518272 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4846518272 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4846518272 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4846518272 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4846518272 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4846518272 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4846518272 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2311 (select marks 7) ⟨5328800775020917721329,5328803587925435704013,24520782308355,24520795053910,Data.p0263,true⟩) 5331103776904534001212 5331106591049925252214 24521257976084 24521270725735 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2311 ⟨5328800775020917721329,5328803587925435704013,24520782308355,24520795053910,Data.p0263,true⟩) 5331103776904534001212 5331106591049925252214 24521257976084 24521270725735 = true :=
  finish (i:=2311) mask leaf

end Psi094.Range34.Chunks.C0263
