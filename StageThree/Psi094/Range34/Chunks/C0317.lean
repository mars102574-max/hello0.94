import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0317
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4959764480
theorem step0 : Link 4959764480 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4959764480 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4959764480 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4959764480 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4959764480 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4959764480 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4959764480 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4959764480 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4959764480 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2365 (select marks 7) ⟨5453320373426927678168,5453323254066846670269,24546178354872,24546191321611,Data.p0317,true⟩) 5455627956920736235788 5455630838822513816236 24546643163924 24546656134759 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2365 ⟨5453320373426927678168,5453323254066846670269,24546178354872,24546191321611,Data.p0317,true⟩) 5455627956920736235788 5455630838822513816236 24546643163924 24546656134759 = true :=
  finish (i:=2365) mask leaf

end Psi094.Range34.Chunks.C0317
