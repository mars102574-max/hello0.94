import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0820
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6014631936
theorem step0 : Link 6014631936 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6014631936 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6014631936 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6014631936 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6014631936 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6014631936 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6014631936 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6014631936 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6014631936 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2868 (select marks 7) ⟨6613164851597341583825,6613168411082394296520,24758203521656,24758218548683,Data.p0820,true⟩) 6615470204784282262146 6615473765704214303439 24758586824596 24758601855719 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2868 ⟨6613164851597341583825,6613168411082394296520,24758203521656,24758218548683,Data.p0820,true⟩) 6615470204784282262146 6615473765704214303439 24758586824596 24758601855719 = true :=
  finish (i:=2868) mask leaf

end Psi094.Range34.Chunks.C0820
