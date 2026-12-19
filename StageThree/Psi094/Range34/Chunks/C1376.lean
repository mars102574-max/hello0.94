import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1376
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7180648448
theorem step0 : Link 7180648448 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7180648448 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7180648448 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7180648448 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7180648448 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7180648448 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7180648448 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7180648448 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7180648448 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7180648448 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7180648448 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3424 (select marks 9) ⟨7895203111116433911420,7895207524215783057781,24953029581005,24953046885408,Data.p1376,true⟩) 7897512341721919365534 7897516756453889954197 24953350650659 24953367959158 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3424 ⟨7895203111116433911420,7895207524215783057781,24953029581005,24953046885408,Data.p1376,true⟩) 7897512341721919365534 7897516756453889954197 24953350650659 24953367959158 = true :=
  finish (i:=3424) mask leaf

end Psi094.Range34.Chunks.C1376
