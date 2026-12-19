import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2206
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8921284608
theorem step0 : Link 8921284608 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8921284608 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8921284608 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8921284608 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8921284608 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8921284608 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8921284608 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8921284608 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8921284608 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8921284608 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8921284608 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4254 (select marks 9) ⟨9809036601826734077284,9809042494692225351400,25191676769918,25191697474001,Data.p2206,true⟩) 9811334736912947454708 9811340631700812295132 25191935202370 25191955910549 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4254 ⟨9809036601826734077284,9809042494692225351400,25191676769918,25191697474001,Data.p2206,true⟩) 9811334736912947454708 9811340631700812295132 25191935202370 25191955910549 = true :=
  finish (i:=4254) mask leaf

end Psi094.Range34.Chunks.C2206
