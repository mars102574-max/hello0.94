import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1037
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6469713920
theorem step0 : Link 6469713920 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6469713920 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6469713920 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6469713920 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6469713920 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6469713920 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6469713920 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6469713920 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6469713920 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3085 (select marks 7) ⟨7113497217023121199361,7113501096506102266203,24838397767188,24838413683047,Data.p1037,true⟩) 7115796784806193964115 7115800665795809127989 24838754112647 24838770032602 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3085 ⟨7113497217023121199361,7113501096506102266203,24838397767188,24838413683047,Data.p1037,true⟩) 7115796784806193964115 7115800665795809127989 24838754112647 24838770032602 = true :=
  finish (i:=3085) mask leaf

end Psi094.Range34.Chunks.C1037
