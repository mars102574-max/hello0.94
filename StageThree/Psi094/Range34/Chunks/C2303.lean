import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2303
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9124708352
theorem step0 : Link 9124708352 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9124708352 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9124708352 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9124708352 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9124708352 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9124708352 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9124708352 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9124708352 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9124708352 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9124708352 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9124708352 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4351 (select marks 9) ⟨10032715885043104898084,10032721966717380710644,25216466099225,25216487200620,Data.p2303,true⟩) 10035023858863530706499 10035029942516000418286 25216718770860 25216739876351 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4351 ⟨10032715885043104898084,10032721966717380710644,25216466099225,25216487200620,Data.p2303,true⟩) 10035023858863530706499 10035029942516000418286 25216718770860 25216739876351 = true :=
  finish (i:=4351) mask leaf

end Psi094.Range34.Chunks.C2303
