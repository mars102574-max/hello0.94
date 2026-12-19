import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0526
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5398069248
theorem step0 : Link 5398069248 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5398069248 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5398069248 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5398069248 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5398069248 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5398069248 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5398069248 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5398069248 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5398069248 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2574 (select marks 7) ⟨5935218831272172904998,5935221983345353735248,24639287877374,24639301700177,Data.p0526,true⟩) 5937527577179359964564 5937530730587127294131 24639714952635 24639728779534 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2574 ⟨5935218831272172904998,5935221983345353735248,24639287877374,24639301700177,Data.p0526,true⟩) 5937527577179359964564 5937530730587127294131 24639714952635 24639728779534 = true :=
  finish (i:=2574) mask leaf

end Psi094.Range34.Chunks.C0526
