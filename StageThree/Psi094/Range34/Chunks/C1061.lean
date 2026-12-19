import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1061
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6520045568
theorem step0 : Link 6520045568 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6520045568 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6520045568 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6520045568 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6520045568 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6520045568 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6520045568 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6520045568 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6520045568 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3109 (select marks 7) ⟨7168867623436815884469,7168871539423575410007,24846918343558,24846934357721,Data.p1061,true⟩) 7171168886807261814834 7171172804310955523262 24847271938625 24847287956884 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3109 ⟨7168867623436815884469,7168871539423575410007,24846918343558,24846934357721,Data.p1061,true⟩) 7171168886807261814834 7171172804310955523262 24847271938625 24847287956884 = true :=
  finish (i:=3109) mask leaf

end Psi094.Range34.Chunks.C1061
