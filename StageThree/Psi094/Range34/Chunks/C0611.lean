import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0611
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5576327168
theorem step0 : Link 5576327168 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5576327168 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5576327168 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5576327168 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5576327168 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5576327168 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5576327168 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5576327168 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5576327168 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2659 (select marks 7) ⟨6131215317395214987662,6131218584070076126430,24675009703110,24675023874073,Data.p0611,true⟩) 6133516885838911272377 6133520153873508456764 24675423128579 24675437303638 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2659 ⟨6131215317395214987662,6131218584070076126430,24675009703110,24675023874073,Data.p0611,true⟩) 6133516885838911272377 6133520153873508456764 24675423128579 24675437303638 = true :=
  finish (i:=2659) mask leaf

end Psi094.Range34.Chunks.C0611
