import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1467
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7371489280
theorem step0 : Link 7371489280 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7371489280 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7371489280 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7371489280 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7371489280 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7371489280 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7371489280 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7371489280 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7371489280 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7371489280 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7371489280 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3515 (select marks 9) ⟨8105024333681151597641,8105028896930761250788,24981869615741,24981887292880,Data.p1467,true⟩) 8107321980567313907070 8107326545471004842998 24982182374321 24982200055556 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3515 ⟨8105024333681151597641,8105028896930761250788,24981869615741,24981887292880,Data.p1467,true⟩) 8107321980567313907070 8107326545471004842998 24982182374321 24982200055556 = true :=
  finish (i:=3515) mask leaf

end Psi094.Range34.Chunks.C1467
