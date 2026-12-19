import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0219
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4754243584
theorem step0 : Link 4754243584 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4754243584 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4754243584 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4754243584 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4754243584 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2267 (select marks 3) ⟨5227369559372191775496,5227372317963382115806,24499646548721,24499659114052,Data.p0219,true⟩) 5229681381113390800370 5229684140935123742685 24500131446661 24500144016088 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2267 ⟨5227369559372191775496,5227372317963382115806,24499646548721,24499659114052,Data.p0219,true⟩) 5229681381113390800370 5229684140935123742685 24500131446661 24500144016088 = true :=
  finish (i:=2267) mask leaf
end Psi094.Range34.Chunks.C0219
