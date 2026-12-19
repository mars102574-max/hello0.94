import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1036
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6467616768
theorem step0 : Link 6467616768 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6467616768 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6467616768 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6467616768 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6467616768 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6467616768 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6467616768 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6467616768 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6467616768 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3084 (select marks 7) ⟨7111194850712172229926,7111198728687038023927,24838041306202,24838057217965,Data.p1036,true⟩) 7113497217023121199361 7113501096506102266203 24838397767188 24838413683047 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3084 ⟨7111194850712172229926,7111198728687038023927,24838041306202,24838057217965,Data.p1036,true⟩) 7113497217023121199361 7113501096506102266203 24838397767188 24838413683047 = true :=
  finish (i:=3084) mask leaf

end Psi094.Range34.Chunks.C1036
