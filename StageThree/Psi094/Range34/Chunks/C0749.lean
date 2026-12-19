import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0749
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5865734144
theorem step0 : Link 5865734144 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5865734144 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5865734144 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5865734144 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5865734144 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5865734144 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5865734144 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5865734144 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5865734144 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2797 (select marks 7) ⟨6449442216898070066033,6449445675291727300722,24730641681597,24730656417808,Data.p0749,true⟩) 6451751372306793387751 6451754832112637113426 24731034712757 24731049453064 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2797 ⟨6449442216898070066033,6449445675291727300722,24730641681597,24730656417808,Data.p0749,true⟩) 6451751372306793387751 6451754832112637113426 24731034712757 24731049453064 = true :=
  finish (i:=2797) mask leaf

end Psi094.Range34.Chunks.C0749
