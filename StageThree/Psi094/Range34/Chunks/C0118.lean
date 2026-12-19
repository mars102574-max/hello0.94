import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0118
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4542431232
theorem step0 : Link 4542431232 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4542431232 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4542431232 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4542431232 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4542431232 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2166 (select marks 3) ⟨4994458904358786888438,4994461540563138951068,24449536308667,24449548460302,Data.p0118,true⟩) 4996764018276853339180 4996766655673755755000 24450043812173 24450055967904 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2166 ⟨4994458904358786888438,4994461540563138951068,24449536308667,24449548460302,Data.p0118,true⟩) 4996764018276853339180 4996766655673755755000 24450043812173 24450055967904 = true :=
  finish (i:=2166) mask leaf
end Psi094.Range34.Chunks.C0118
