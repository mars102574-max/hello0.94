import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0361
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5052039168
theorem step0 : Link 5052039168 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5052039168 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5052039168 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5052039168 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5052039168 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5052039168 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5052039168 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5052039168 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5052039168 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2409 (select marks 7) ⟨5554756082944251881471,5554759019431956660097,24566446315722,24566459462685,Data.p0361,true⟩) 5557063556946491522863 5557066494711114525729 24566902636824 24566915787883 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2409 ⟨5554756082944251881471,5554759019431956660097,24566446315722,24566459462685,Data.p0361,true⟩) 5557063556946491522863 5557066494711114525729 24566902636824 24566915787883 = true :=
  finish (i:=2409) mask leaf

end Psi094.Range34.Chunks.C0361
