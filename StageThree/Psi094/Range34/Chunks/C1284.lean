import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1284
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6987710464
theorem step0 : Link 6987710464 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6987710464 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6987710464 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6987710464 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6987710464 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6987710464 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6987710464 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6987710464 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6987710464 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6987710464 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6987710464 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3332 (select marks 9) ⟨7683061161471622253705,7683065425930278266235,24923082706489,24923099634060,Data.p1284,true⟩) 7685367546335100526406 7685371812391808437512 24923412639951 24923429571618 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3332 ⟨7683061161471622253705,7683065425930278266235,24923082706489,24923099634060,Data.p1284,true⟩) 7685367546335100526406 7685371812391808437512 24923412639951 24923429571618 = true :=
  finish (i:=3332) mask leaf

end Psi094.Range34.Chunks.C1284
