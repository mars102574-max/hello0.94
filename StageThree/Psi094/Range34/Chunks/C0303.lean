import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0303
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4930404352
theorem step0 : Link 4930404352 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4930404352 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4930404352 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4930404352 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4930404352 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4930404352 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4930404352 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4930404352 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4930404352 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2351 (select marks 7) ⟨5421030975041990555341,5421033838061092777657,24539650311322,24539663220717,Data.p0303,true⟩) 5423331662743071188354 5423334527015470154582 24540117887701 24540130801192 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2351 ⟨5421030975041990555341,5421033838061092777657,24539650311322,24539663220717,Data.p0303,true⟩) 5423331662743071188354 5423334527015470154582 24540117887701 24540130801192 = true :=
  finish (i:=2351) mask leaf

end Psi094.Range34.Chunks.C0303
