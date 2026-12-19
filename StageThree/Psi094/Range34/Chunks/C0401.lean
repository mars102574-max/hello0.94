import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0401
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5135925248
theorem step0 : Link 5135925248 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5135925248 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5135925248 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5135925248 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5135925248 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5135925248 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5135925248 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5135925248 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5135925248 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2449 (select marks 7) ⟨5646989754583385860793,5646992742498300156009,24584553034197,24584566345000,Data.p0401,true⟩) 5649301301379451566380 5649304290587316159675 24585001903597 24585015218496 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2449 ⟨5646989754583385860793,5646992742498300156009,24584553034197,24584566345000,Data.p0401,true⟩) 5649301301379451566380 5649304290587316159675 24585001903597 24585015218496 = true :=
  finish (i:=2449) mask leaf

end Psi094.Range34.Chunks.C0401
