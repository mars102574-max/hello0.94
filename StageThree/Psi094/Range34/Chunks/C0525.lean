import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0525
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5395972096
theorem step0 : Link 5395972096 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5395972096 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5395972096 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5395972096 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5395972096 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5395972096 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5395972096 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5395972096 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5395972096 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2573 (select marks 7) ⟨5932914757516651840638,5932917908258292237111,24638860636160,24638874454867,Data.p0525,true⟩) 5935218831272172904998 5935221983345353735248 24639287877374 24639301700177 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2573 ⟨5932914757516651840638,5932917908258292237111,24638860636160,24638874454867,Data.p0525,true⟩) 5935218831272172904998 5935221983345353735248 24639287877374 24639301700177 = true :=
  finish (i:=2573) mask leaf

end Psi094.Range34.Chunks.C0525
