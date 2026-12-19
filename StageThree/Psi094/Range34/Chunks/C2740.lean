import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2740
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 10041163776
theorem step0 : Link 10041163776 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 10041163776 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 10041163776 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 10041163776 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 10041163776 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 10041163776 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 10041163776 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 10041163776 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 10041163776 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 10041163776 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 10041163776 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4788 (select marks 9) ⟨11040420934549345299058,11040427909313295395532,25321696043408,25321718934755,Data.p2740,true⟩) 11042723472104027008342 11042730449013141953807 25321925655915 25321948551358 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4788 ⟨11040420934549345299058,11040427909313295395532,25321696043408,25321718934755,Data.p2740,true⟩) 11042723472104027008342 11042730449013141953807 25321925655915 25321948551358 = true :=
  finish (i:=4788) mask leaf

end Psi094.Range34.Chunks.C2740
