import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0111
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4527751168
theorem step0 : Link 4527751168 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4527751168 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4527751168 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4527751168 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4527751168 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2159 (select marks 3) ⟨4978304914175738067681,4978307542032262741958,24445977209894,24445989332857,Data.p0111,true⟩) 4980616293146157240435 4980618922196101130570 24446486358478 24446498485537 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2159 ⟨4978304914175738067681,4978307542032262741958,24445977209894,24445989332857,Data.p0111,true⟩) 4980616293146157240435 4980618922196101130570 24446486358478 24446498485537 = true :=
  finish (i:=2159) mask leaf
end Psi094.Range34.Chunks.C0111
