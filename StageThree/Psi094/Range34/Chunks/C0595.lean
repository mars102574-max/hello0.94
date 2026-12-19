import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0595
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5542772736
theorem step0 : Link 5542772736 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5542772736 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5542772736 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5542772736 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5542772736 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5542772736 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5542772736 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5542772736 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5542772736 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2643 (select marks 7) ⟨6094313271397255704751,6094316516317819437764,24668373666109,24668387771536,Data.p0595,true⟩) 6096620314123508183748 6096623560401497671148 24668789593882 24668803703405 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2643 ⟨6094313271397255704751,6094316516317819437764,24668373666109,24668387771536,Data.p0595,true⟩) 6096620314123508183748 6096623560401497671148 24668789593882 24668803703405 = true :=
  finish (i:=2643) mask leaf

end Psi094.Range34.Chunks.C0595
