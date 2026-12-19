import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0990
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6371147776
theorem step0 : Link 6371147776 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6371147776 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6371147776 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6371147776 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6371147776 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6371147776 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6371147776 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6371147776 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6371147776 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3038 (select marks 7) ⟨7005170761871895987054,7005174570648191507254,24821517903847,24821533627194,Data.p0990,true⟩) 7007469325624442602200 7007473135890907343247 24821879761355 24821895488798 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3038 ⟨7005170761871895987054,7005174570648191507254,24821517903847,24821533627194,Data.p0990,true⟩) 7007469325624442602200 7007473135890907343247 24821879761355 24821895488798 = true :=
  finish (i:=3038) mask leaf

end Psi094.Range34.Chunks.C0990
