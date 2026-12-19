import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0743
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5853151232
theorem step0 : Link 5853151232 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5853151232 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5853151232 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5853151232 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5853151232 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5853151232 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5853151232 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5853151232 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5853151232 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2791 (select marks 7) ⟨6435607319525578328607,6435610769465250810839,24728280539674,24728295251309,Data.p0743,true⟩) 6437906734077809904812 6437910185422049424536 24728674415615 24728689131346 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2791 ⟨6435607319525578328607,6435610769465250810839,24728280539674,24728295251309,Data.p0743,true⟩) 6437906734077809904812 6437910185422049424536 24728674415615 24728689131346 = true :=
  finish (i:=2791) mask leaf

end Psi094.Range34.Chunks.C0743
