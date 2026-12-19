import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0199
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4712300544
theorem step0 : Link 4712300544 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4712300544 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4712300544 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4712300544 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4712300544 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2247 (select marks 3) ⟨5181227766486613847709,5181230500587394267615,24489903409309,24489915892720,Data.p0199,true⟩) 5183537811928081138310 5183540547251617617707 24490392622274 24490405109781 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2247 ⟨5181227766486613847709,5181230500587394267615,24489903409309,24489915892720,Data.p0199,true⟩) 5183537811928081138310 5183540547251617617707 24490392622274 24490405109781 = true :=
  finish (i:=2247) mask leaf
end Psi094.Range34.Chunks.C0199
