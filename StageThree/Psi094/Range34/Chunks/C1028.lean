import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1028
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6450839552
theorem step0 : Link 6450839552 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6450839552 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6450839552 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6450839552 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6450839552 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6450839552 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6450839552 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6450839552 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6450839552 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3076 (select marks 7) ⟨7092763114825088964884,7092766980739978512677,24835185450269,24835201329264,Data.p1028,true⟩) 7095062459743806455466 7095066327162036896309 24835542838188 24835558721279 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3076 ⟨7092763114825088964884,7092766980739978512677,24835185450269,24835201329264,Data.p1028,true⟩) 7095062459743806455466 7095066327162036896309 24835542838188 24835558721279 = true :=
  finish (i:=3076) mask leaf

end Psi094.Range34.Chunks.C1028
