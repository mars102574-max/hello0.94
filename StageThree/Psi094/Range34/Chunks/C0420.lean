import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0420
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5175771136
theorem step0 : Link 5175771136 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5175771136 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5175771136 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5175771136 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5175771136 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5175771136 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5175771136 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5175771136 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5175771136 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2468 (select marks 7) ⟨5690808789576766606887,5690811802060582148948,24593050373828,24593063762455,Data.p0420,true⟩) 5693117396976828700698 5693120410758497066428 24593495788267 24593509180990 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2468 ⟨5690808789576766606887,5690811802060582148948,24593050373828,24593063762455,Data.p0420,true⟩) 5693117396976828700698 5693120410758497066428 24593495788267 24593509180990 = true :=
  finish (i:=2468) mask leaf

end Psi094.Range34.Chunks.C0420
