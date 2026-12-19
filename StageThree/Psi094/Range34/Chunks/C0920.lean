import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0920
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6224347136
theorem step0 : Link 6224347136 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6224347136 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6224347136 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6224347136 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6224347136 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6224347136 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6224347136 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6224347136 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6224347136 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2968 (select marks 7) ⟨6843762786495115764321,6843766491419718554462,24795887276600,24795902713227,Data.p0920,true⟩) 6846074536697376307345 6846078243095524393632 24796257667106 24796273107829 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2968 ⟨6843762786495115764321,6843766491419718554462,24795887276600,24795902713227,Data.p0920,true⟩) 6846074536697376307345 6846078243095524393632 24796257667106 24796273107829 = true :=
  finish (i:=2968) mask leaf

end Psi094.Range34.Chunks.C0920
