import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1012
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6417285120
theorem step0 : Link 6417285120 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6417285120 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6417285120 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6417285120 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6417285120 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6417285120 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6417285120 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6417285120 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6417285120 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3060 (select marks 7) ⟨7055878566742338775301,7055882408462530980232,24829451387914,24829467201373,Data.p1012,true⟩) 7058176735314479070042 7058180578531652298542 24829810644238 24829826461793 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3060 ⟨7055878566742338775301,7055882408462530980232,24829451387914,24829467201373,Data.p1012,true⟩) 7058176735314479070042 7058180578531652298542 24829810644238 24829826461793 = true :=
  finish (i:=3060) mask leaf

end Psi094.Range34.Chunks.C1012
