import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0285
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4892655616
theorem step0 : Link 4892655616 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4892655616 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4892655616 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4892655616 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4892655616 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4892655616 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4892655616 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4892655616 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4892655616 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2333 (select marks 7) ⟨5379539554641106989674,5379542395064499583914,24531199755002,24531212590669,Data.p0285,true⟩) 5381845840714169950507 5381848682387739626734 24531670938160 24531683777923 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2333 ⟨5379539554641106989674,5379542395064499583914,24531199755002,24531212590669,Data.p0285,true⟩) 5381845840714169950507 5381848682387739626734 24531670938160 24531683777923 = true :=
  finish (i:=2333) mask leaf

end Psi094.Range34.Chunks.C0285
