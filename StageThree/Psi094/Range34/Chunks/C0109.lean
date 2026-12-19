import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0109
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4523556864
theorem step0 : Link 4523556864 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4523556864 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4523556864 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4523556864 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4523556864 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2157 (select marks 3) ⟨4973694340225852759936,4973696965702856174987,24444958204863,24444970319634,Data.p0109,true⟩) 4976004535077287754205 4976007161746412021651 24445467825429 24445479944296 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2157 ⟨4973694340225852759936,4973696965702856174987,24444958204863,24444970319634,Data.p0109,true⟩) 4976004535077287754205 4976007161746412021651 24445467825429 24445479944296 = true :=
  finish (i:=2157) mask leaf
end Psi094.Range34.Chunks.C0109
