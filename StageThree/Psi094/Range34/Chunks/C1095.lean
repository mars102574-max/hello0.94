import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1095
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6591348736
theorem step0 : Link 6591348736 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6591348736 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6591348736 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6591348736 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6591348736 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6591348736 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6591348736 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6591348736 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6591348736 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3143 (select marks 7) ⟨7247270947286468562735,7247274915392407331079,24858877235964,24858893389391,Data.p1095,true⟩) 7249578811952627950881 7249582781591896580943 24859227006527 24859243164050 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3143 ⟨7247270947286468562735,7247274915392407331079,24858877235964,24858893389391,Data.p1095,true⟩) 7249578811952627950881 7249582781591896580943 24859227006527 24859243164050 = true :=
  finish (i:=3143) mask leaf

end Psi094.Range34.Chunks.C1095
