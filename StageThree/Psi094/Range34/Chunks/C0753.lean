import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0753
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5874122752
theorem step0 : Link 5874122752 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5874122752 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5874122752 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5874122752 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5874122752 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5874122752 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5874122752 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5874122752 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5874122752 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2801 (select marks 7) ⟨6458676091013022201306,6458679555055833543373,24732212963971,24732227716566,Data.p0753,true⟩) 6460983946292445027366 6460987411748260304357 24732605433954 24732620190645 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2801 ⟨6458676091013022201306,6458679555055833543373,24732212963971,24732227716566,Data.p0753,true⟩) 6460983946292445027366 6460987411748260304357 24732605433954 24732620190645 = true :=
  finish (i:=2801) mask leaf

end Psi094.Range34.Chunks.C0753
