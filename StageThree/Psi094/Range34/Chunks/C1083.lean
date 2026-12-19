import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1083
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6566182912
theorem step0 : Link 6566182912 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6566182912 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6566182912 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6566182912 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6566182912 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6566182912 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6566182912 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6566182912 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6566182912 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3131 (select marks 7) ⟨7219594100551837841496,7219598050175065054710,24854671287187,24854687391462,Data.p1083,true⟩) 7221896380168752554165 7221900331317360017818 24855022398088 24855038506459 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3131 ⟨7219594100551837841496,7219598050175065054710,24854671287187,24854687391462,Data.p1083,true⟩) 7221896380168752554165 7221900331317360017818 24855022398088 24855038506459 = true :=
  finish (i:=3131) mask leaf

end Psi094.Range34.Chunks.C1083
