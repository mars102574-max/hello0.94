import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1062
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6522142720
theorem step0 : Link 6522142720 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6522142720 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6522142720 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6522142720 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6522142720 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6522142720 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6522142720 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6522142720 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6522142720 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3110 (select marks 7) ⟨7171168886807261814834,7171172804310955523262,24847271938625,24847287956884,Data.p1062,true⟩) 7173477798678188988019 7173481717703415116688 24847625420009 24847641442364 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3110 ⟨7171168886807261814834,7171172804310955523262,24847271938625,24847287956884,Data.p1062,true⟩) 7173477798678188988019 7173481717703415116688 24847625420009 24847641442364 = true :=
  finish (i:=3110) mask leaf

end Psi094.Range34.Chunks.C1062
