import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0082
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4466933760
theorem step0 : Link 4466933760 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4466933760 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4466933760 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4466933760 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4466933760 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2130 (select marks 3) ⟨4911440954467242769232,4911443547948159047336,24431108396078,24431120400257,Data.p0082,true⟩) 4913744771236382088693 4913747365896974023119 24431624475140 24431636483415 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2130 ⟨4911440954467242769232,4911443547948159047336,24431108396078,24431120400257,Data.p0082,true⟩) 4913744771236382088693 4913747365896974023119 24431624475140 24431636483415 = true :=
  finish (i:=2130) mask leaf
end Psi094.Range34.Chunks.C0082
