import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1244
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6903824384
theorem step0 : Link 6903824384 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6903824384 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6903824384 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6903824384 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6903824384 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6903824384 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6903824384 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6903824384 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6903824384 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6903824384 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6903824384 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3292 (select marks 9) ⟨7590840177696365925989,7590844378389724502718,24909803519581,24909820283312,Data.p1244,true⟩) 7593151000890173432001 7593155203171912859536 24910137461377 24910154229204 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3292 ⟨7590840177696365925989,7590844378389724502718,24909803519581,24909820283312,Data.p1244,true⟩) 7593151000890173432001 7593155203171912859536 24910137461377 24910154229204 = true :=
  finish (i:=3292) mask leaf

end Psi094.Range34.Chunks.C1244
