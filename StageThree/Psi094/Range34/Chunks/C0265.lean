import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0265
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4850712576
theorem step0 : Link 4850712576 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4850712576 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4850712576 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4850712576 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4850712576 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4850712576 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4850712576 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4850712576 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4850712576 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2313 (select marks 7) ⟨5333412353102228458509,5333415168491841893266,24521733438121,24521746191868,Data.p0265,true⟩) 5335718897843040011390 5335721714526191754021 24522208694639 24522221452482 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2313 ⟨5333412353102228458509,5333415168491841893266,24521733438121,24521746191868,Data.p0265,true⟩) 5335718897843040011390 5335721714526191754021 24522208694639 24522221452482 = true :=
  finish (i:=2313) mask leaf

end Psi094.Range34.Chunks.C0265
