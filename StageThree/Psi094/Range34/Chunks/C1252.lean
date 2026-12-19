import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1252
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6920601600
theorem step0 : Link 6920601600 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6920601600 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6920601600 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6920601600 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6920601600 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6920601600 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6920601600 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6920601600 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6920601600 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6920601600 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6920601600 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3300 (select marks 9) ⟨7609286389279207560555,7609290602646223289655,24912472218346,24912489014845,Data.p1252,true⟩) 7611594719646545895587 7611598934600208495249 24912805350705 24912822151300 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3300 ⟨7609286389279207560555,7609290602646223289655,24912472218346,24912489014845,Data.p1252,true⟩) 7611594719646545895587 7611598934600208495249 24912805350705 24912822151300 = true :=
  finish (i:=3300) mask leaf

end Psi094.Range34.Chunks.C1252
