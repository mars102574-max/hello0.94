import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1506
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7453278208
theorem step0 : Link 7453278208 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7453278208 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7453278208 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7453278208 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7453278208 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7453278208 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7453278208 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7453278208 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7453278208 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7453278208 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7453278208 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3554 (select marks 9) ⟨8194973850145735134850,8194978478881035827702,24994001753662,24994019590545,Data.p1506,true⟩) 8197282247935341487063 8197286878348883321008 24994311080622 24994328921601 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3554 ⟨8194973850145735134850,8194978478881035827702,24994001753662,24994019590545,Data.p1506,true⟩) 8197282247935341487063 8197286878348883321008 24994311080622 24994328921601 = true :=
  finish (i:=3554) mask leaf

end Psi094.Range34.Chunks.C1506
