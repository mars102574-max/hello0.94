import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0270
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4861198336
theorem step0 : Link 4861198336 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4861198336 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4861198336 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4861198336 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4861198336 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4861198336 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4861198336 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4861198336 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4861198336 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2318 (select marks 7) ⟨5344940537224963708196,5344943358882959439932,24524107669084,24524120443311,Data.p0270,true⟩) 5347234507626543044157 5347237330522929807687 24524581900677 24524594679000 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2318 ⟨5344940537224963708196,5344943358882959439932,24524107669084,24524120443311,Data.p0270,true⟩) 5347234507626543044157 5347237330522929807687 24524581900677 24524594679000 = true :=
  finish (i:=2318) mask leaf

end Psi094.Range34.Chunks.C0270
