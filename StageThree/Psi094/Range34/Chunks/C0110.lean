import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0110
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4525654016
theorem step0 : Link 4525654016 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4525654016 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4525654016 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4525654016 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4525654016 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2158 (select marks 3) ⟨4976004535077287754205,4976007161746412021651,24445467825429,24445479944296,Data.p0110,true⟩) 4978304914175738067681 4978307542032262741958 24445977209894 24445989332857 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2158 ⟨4976004535077287754205,4976007161746412021651,24445467825429,24445479944296,Data.p0110,true⟩) 4978304914175738067681 4978307542032262741958 24445977209894 24445989332857 = true :=
  finish (i:=2158) mask leaf
end Psi094.Range34.Chunks.C0110
