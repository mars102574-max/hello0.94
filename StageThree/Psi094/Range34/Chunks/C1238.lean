import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1238
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 6891241472
theorem step0 : Link 6891241472 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6891241472 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6891241472 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6891241472 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6891241472 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6891241472 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6891241472 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6891241472 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 6891241472 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 6891241472 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 6891241472 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3286 (select marks 9) ⟨7576991693772624931353,7576995884961439444760,24907797736047,24907814475202,Data.p1238,true⟩) 7579297287079094224042 7579301479849176601903 24908132287510 24908149030761 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3286 ⟨7576991693772624931353,7576995884961439444760,24907797736047,24907814475202,Data.p1238,true⟩) 7579297287079094224042 7579301479849176601903 24908132287510 24908149030761 = true :=
  finish (i:=3286) mask leaf

end Psi094.Range34.Chunks.C1238
