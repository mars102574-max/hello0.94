import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0161
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4632608768
theorem step0 : Link 4632608768 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4632608768 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4632608768 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4632608768 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4632608768 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2209 (select marks 3) ⟨5093608030884726954563,5093610718816029697522,24471150156531,24471162484294,Data.p0161,true⟩) 5095913664915478348901 5095916354054245881614 24471647783248 24471660115107 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2209 ⟨5093608030884726954563,5093610718816029697522,24471150156531,24471162484294,Data.p0161,true⟩) 5095913664915478348901 5095916354054245881614 24471647783248 24471660115107 = true :=
  finish (i:=2209) mask leaf
end Psi094.Range34.Chunks.C0161
