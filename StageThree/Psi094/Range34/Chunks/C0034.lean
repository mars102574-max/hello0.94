import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0034
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4366270464
theorem step0 : Link 4366270464 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4366270464 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4366270464 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4366270464 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4366270464 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2082 (select marks 3) ⟨4800777945417411574056,4800780482596449769046,24406047334159,24406059141730,Data.p0034,true⟩) 4803079851022428332967 4803082389363919516394 24406575308504 24406587120171 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2082 ⟨4800777945417411574056,4800780482596449769046,24406047334159,24406059141730,Data.p0034,true⟩) 4803079851022428332967 4803082389363919516394 24406575308504 24406587120171 = true :=
  finish (i:=2082) mask leaf
end Psi094.Range34.Chunks.C0034
