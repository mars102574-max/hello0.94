import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1404
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7239368704
theorem step0 : Link 7239368704 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7239368704 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7239368704 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7239368704 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7239368704 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7239368704 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7239368704 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7239368704 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7239368704 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7239368704 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7239368704 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3452 (select marks 9) ⟨7959755259443972172458,7959759718651295517961,24961984279577,24962001698668,Data.p1404,true⟩) 7962052363253853748621 7962056824099460491894 24962302745313 24962320168500 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3452 ⟨7959755259443972172458,7959759718651295517961,24961984279577,24962001698668,Data.p1404,true⟩) 7962052363253853748621 7962056824099460491894 24962302745313 24962320168500 = true :=
  finish (i:=3452) mask leaf

end Psi094.Range34.Chunks.C1404
