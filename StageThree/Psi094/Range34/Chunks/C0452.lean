import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0452
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5242880000
theorem step0 : Link 5242880000 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5242880000 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5242880000 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5242880000 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5242880000 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5242880000 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5242880000 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5242880000 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5242880000 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2500 (select marks 7) ⟨5764598210792100446016,5764601264993071946285,24607214891594,24607228411293,Data.p0452,true⟩) 5766910485307827928378 5766913540819767525323 24607654605836 24607668129631 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2500 ⟨5764598210792100446016,5764601264993071946285,24607214891594,24607228411293,Data.p0452,true⟩) 5766910485307827928378 5766913540819767525323 24607654605836 24607668129631 = true :=
  finish (i:=2500) mask leaf

end Psi094.Range34.Chunks.C0452
