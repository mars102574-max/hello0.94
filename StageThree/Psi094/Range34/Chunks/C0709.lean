import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0709
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5781848064
theorem step0 : Link 5781848064 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5781848064 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5781848064 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5781848064 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5781848064 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5781848064 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5781848064 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5781848064 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5781848064 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2757 (select marks 7) ⟨6357223441185279323317,6357226843374345953947,24714804105464,24714818677835,Data.p0709,true⟩) 6359524914642337966740 6359528318225015680687 24715202837932 24715217414399 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2757 ⟨6357223441185279323317,6357226843374345953947,24714804105464,24714818677835,Data.p0709,true⟩) 6359524914642337966740 6359528318225015680687 24715202837932 24715217414399 = true :=
  finish (i:=2757) mask leaf

end Psi094.Range34.Chunks.C0709
