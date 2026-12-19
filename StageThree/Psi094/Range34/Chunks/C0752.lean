import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0752
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5872025600
theorem step0 : Link 5872025600 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5872025600 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5872025600 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5872025600 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5872025600 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5872025600 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5872025600 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5872025600 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5872025600 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2800 (select marks 7) ⟨6456363016828898596069,6456366479456081007899,24731820353844,24731835102343,Data.p0752,true⟩) 6458676091013022201306 6458679555055833543373 24732212963971 24732227716566 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2800 ⟨6456363016828898596069,6456366479456081007899,24731820353844,24731835102343,Data.p0752,true⟩) 6458676091013022201306 6458679555055833543373 24732212963971 24732227716566 = true :=
  finish (i:=2800) mask leaf

end Psi094.Range34.Chunks.C0752
