import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0112
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4529848320
theorem step0 : Link 4529848320 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4529848320 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4529848320 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4529848320 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4529848320 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2160 (select marks 3) ⟨4980616293146157240435,4980618922196101130570,24446486358478,24446498485537,Data.p0112,true⟩) 4982921535238796920273 4982924165479331287435 24446995271399 24447007402554 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2160 ⟨4980616293146157240435,4980618922196101130570,24446486358478,24446498485537,Data.p0112,true⟩) 4982921535238796920273 4982924165479331287435 24446995271399 24447007402554 = true :=
  finish (i:=2160) mask leaf
end Psi094.Range34.Chunks.C0112
