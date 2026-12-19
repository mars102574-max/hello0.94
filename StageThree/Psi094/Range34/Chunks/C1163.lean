import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1163
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6733955072
theorem step0 : Link 6733955072 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6733955072 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6733955072 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6733955072 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6733955072 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6733955072 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6733955072 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6733955072 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6733955072 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3211 (select marks 7) ⟨7404081169508646763225,7404085242816897906965,24882411735114,24882428167069,Data.p1163,true⟩) 7406379499008744280529 7406383573868047374152 24882754099610 24882770535661 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3211 ⟨7404081169508646763225,7404085242816897906965,24882411735114,24882428167069,Data.p1163,true⟩) 7406379499008744280529 7406383573868047374152 24882754099610 24882770535661 = true :=
  finish (i:=3211) mask leaf

end Psi094.Range34.Chunks.C1163
