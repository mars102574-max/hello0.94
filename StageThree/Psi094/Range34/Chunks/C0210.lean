import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0210
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4735369216
theorem step0 : Link 4735369216 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4735369216 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4735369216 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4735369216 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4735369216 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2258 (select marks 3) ⟨5206598218914067178434,5206600966462712146741,24495272817140,24495285345607,Data.p0210,true⟩) 5208904716725396608953 5208907465498671269186 24495759647382 24495772179945 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2258 ⟨5206598218914067178434,5206600966462712146741,24495272817140,24495285345607,Data.p0210,true⟩) 5208904716725396608953 5208907465498671269186 24495759647382 24495772179945 = true :=
  finish (i:=2258) mask leaf
end Psi094.Range34.Chunks.C0210
