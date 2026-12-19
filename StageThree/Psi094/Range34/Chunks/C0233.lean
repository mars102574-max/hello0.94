import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0233
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4783603712
theorem step0 : Link 4783603712 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4783603712 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4783603712 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4783603712 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4783603712 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2281 (select marks 3) ⟨5259636000327561737921,5259638776124684682320,24506415736590,24506428359265,Data.p0233,true⟩) 5261940440900198516163 5261943217928717023311 24506897659026 24506910285797 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2281 ⟨5259636000327561737921,5259638776124684682320,24506415736590,24506428359265,Data.p0233,true⟩) 5261940440900198516163 5261943217928717023311 24506897659026 24506910285797 = true :=
  finish (i:=2281) mask leaf
end Psi094.Range34.Chunks.C0233
