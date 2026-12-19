import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0589
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5530189824
theorem step0 : Link 5530189824 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5530189824 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5530189824 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5530189824 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5530189824 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5530189824 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5530189824 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5530189824 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5530189824 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2637 (select marks 7) ⟨6080474668924599208137,6080477905709855195637,24665874789869,24665888870720,Data.p0589,true⟩) 6082783525296049170121 6082786763437718593064 24666291663839 24666305748786 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2637 ⟨6080474668924599208137,6080477905709855195637,24665874789869,24665888870720,Data.p0589,true⟩) 6082783525296049170121 6082786763437718593064 24666291663839 24666305748786 = true :=
  finish (i:=2637) mask leaf

end Psi094.Range34.Chunks.C0589
