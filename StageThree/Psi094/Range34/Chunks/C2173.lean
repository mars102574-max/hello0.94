import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2173
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8852078592
theorem step0 : Link 8852078592 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8852078592 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8852078592 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8852078592 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8852078592 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8852078592 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8852078592 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8852078592 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8852078592 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8852078592 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8852078592 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4221 (select marks 9) ⟨9732972640143688089054,9732978469587390942482,25183114241689,25183134810604,Data.p2173,true⟩) 9735277788397622065227 9735283619747569705984 25183374694371 25183395267382 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4221 ⟨9732972640143688089054,9732978469587390942482,25183114241689,25183134810604,Data.p2173,true⟩) 9735277788397622065227 9735283619747569705984 25183374694371 25183395267382 = true :=
  finish (i:=4221) mask leaf

end Psi094.Range34.Chunks.C2173
