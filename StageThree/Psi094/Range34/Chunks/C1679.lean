import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1679
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7816085504
theorem step0 : Link 7816085504 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7816085504 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7816085504 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7816085504 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7816085504 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7816085504 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7816085504 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7816085504 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7816085504 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7816085504 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7816085504 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3727 (select marks 9) ⟨8593821537242587608574,8593826461663890245797,25046260985433,25046279530924,Data.p1679,true⟩) 8596124566992519928241 8596129493149835594484 25046555955860 25046574505447 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3727 ⟨8593821537242587608574,8593826461663890245797,25046260985433,25046279530924,Data.p1679,true⟩) 8596124566992519928241 8596129493149835594484 25046555955860 25046574505447 = true :=
  finish (i:=3727) mask leaf

end Psi094.Range34.Chunks.C1679
