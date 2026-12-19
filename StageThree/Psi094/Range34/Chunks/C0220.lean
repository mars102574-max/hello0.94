import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0220
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4756340736
theorem step0 : Link 4756340736 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4756340736 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4756340736 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4756340736 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4756340736 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2268 (select marks 3) ⟨5229681381113390800370,5229684140935123742685,24500131446661,24500144016088,Data.p0220,true⟩) 5231987748260053555823 5231990509309771764816 24500616130848 24500628704371 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2268 ⟨5229681381113390800370,5229684140935123742685,24500131446661,24500144016088,Data.p0220,true⟩) 5231987748260053555823 5231990509309771764816 24500616130848 24500628704371 = true :=
  finish (i:=2268) mask leaf
end Psi094.Range34.Chunks.C0220
