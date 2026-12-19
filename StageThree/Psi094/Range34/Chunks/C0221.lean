import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0221
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4758437888
theorem step0 : Link 4758437888 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4758437888 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4758437888 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4758437888 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4758437888 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2269 (select marks 3) ⟨5231987748260053555823,5231990509309771764816,24500616130848,24500628704371,Data.p0221,true⟩) 5234285450978145233126 5234288213251571533901 24501100601469 24501113179088 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2269 ⟨5231987748260053555823,5231990509309771764816,24500616130848,24500628704371,Data.p0221,true⟩) 5234285450978145233126 5234288213251571533901 24501100601469 24501113179088 = true :=
  finish (i:=2269) mask leaf
end Psi094.Range34.Chunks.C0221
