import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2742
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 10045358080
theorem step0 : Link 10045358080 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 10045358080 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 10045358080 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 10045358080 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 10045358080 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 10045358080 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 10045358080 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 10045358080 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 10045358080 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 10045358080 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 10045358080 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4790 (select marks 9) ⟨11045032057192071586426,11045039036209166595289,25322155220478,25322178120017,Data.p2742,true⟩) 11047341498848744702627 11047348479974952204363 25322384737120 25322407640755 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4790 ⟨11045032057192071586426,11045039036209166595289,25322155220478,25322178120017,Data.p2742,true⟩) 11047341498848744702627 11047348479974952204363 25322384737120 25322407640755 = true :=
  finish (i:=4790) mask leaf

end Psi094.Range34.Chunks.C2742
