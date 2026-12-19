import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1865
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8206155776
theorem step0 : Link 8206155776 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8206155776 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8206155776 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8206155776 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8206155776 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8206155776 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8206155776 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8206155776 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8206155776 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8206155776 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8206155776 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3913 (select marks 9) ⟨9022754051915662965732,9022759307498789285108,25099807527070,25099826834417,Data.p1865,true⟩) 9025062481578868952700 9025067738968974178025 25100088478073 25100107789516 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3913 ⟨9022754051915662965732,9022759307498789285108,25099807527070,25099826834417,Data.p1865,true⟩) 9025062481578868952700 9025067738968974178025 25100088478073 25100107789516 = true :=
  finish (i:=3913) mask leaf

end Psi094.Range34.Chunks.C1865
