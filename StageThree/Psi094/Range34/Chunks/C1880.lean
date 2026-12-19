import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1880
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8237613056
theorem step0 : Link 8237613056 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8237613056 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8237613056 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8237613056 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8237613056 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8237613056 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8237613056 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8237613056 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8237613056 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8237613056 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8237613056 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3928 (select marks 9) ⟨9057356635547549465039,9057361918248516563512,25104014272655,25104033641442,Data.p1880,true⟩) 9059658987707409526105 9059664272209981146926 25104294150906 25104313523789 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3928 ⟨9057356635547549465039,9057361918248516563512,25104014272655,25104033641442,Data.p1880,true⟩) 9059658987707409526105 9059664272209981146926 25104294150906 25104313523789 = true :=
  finish (i:=3928) mask leaf

end Psi094.Range34.Chunks.C1880
