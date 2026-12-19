import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1215
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6843006976
theorem step0 : Link 6843006976 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6843006976 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6843006976 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6843006976 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6843006976 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6843006976 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6843006976 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6843006976 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6843006976 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6843006976 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6843006976 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3263 (select marks 9) ⟨7523987545067826120527,7523991699851137025965,24900074821901,24900091466848,Data.p1215,true⟩) 7526285202598308520542 7526289358951951076004 24900411731185 24900428380228 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3263 ⟨7523987545067826120527,7523991699851137025965,24900074821901,24900091466848,Data.p1215,true⟩) 7526285202598308520542 7526289358951951076004 24900411731185 24900428380228 = true :=
  finish (i:=3263) mask leaf

end Psi094.Range34.Chunks.C1215
