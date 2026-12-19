import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0049
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4397727744
theorem step0 : Link 4397727744 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4397727744 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4397727744 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4397727744 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4397727744 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2097 (select marks 3) ⟨4835353054548386538790,4835355609258619267082,24413940451572,24413952320583,Data.p0049,true⟩) 4837661246486734656161 4837663802367690930002 24414464650159 24414476523266 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2097 ⟨4835353054548386538790,4835355609258619267082,24413940451572,24413952320583,Data.p0049,true⟩) 4837661246486734656161 4837663802367690930002 24414464650159 24414476523266 = true :=
  finish (i:=2097) mask leaf
end Psi094.Range34.Chunks.C0049
