import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0310
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4945084416
theorem step0 : Link 4945084416 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4945084416 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4945084416 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4945084416 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4945084416 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4945084416 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4945084416 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4945084416 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4945084416 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2358 (select marks 7) ⟨5437174121889636567866,5437176993709897788310,24542919177944,24542932116011,Data.p0310,true⟩) 5439473778409897532556 5439476651485286744919 24543385366552 24543398308715 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2358 ⟨5437174121889636567866,5437176993709897788310,24542919177944,24542932116011,Data.p0310,true⟩) 5439473778409897532556 5439476651485286744919 24543385366552 24543398308715 = true :=
  finish (i:=2358) mask leaf

end Psi094.Range34.Chunks.C0310
