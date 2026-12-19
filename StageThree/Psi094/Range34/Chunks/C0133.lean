import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0133
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4573888512
theorem step0 : Link 4573888512 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4573888512 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4573888512 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4573888512 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4573888512 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2181 (select marks 3) ⟨5029044866387863546843,5029047520561221002398,24457124374042,24457136587117,Data.p0133,true⟩) 5031355000094554750786 5031357655468183080576 24457628387934 24457640605105 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2181 ⟨5029044866387863546843,5029047520561221002398,24457124374042,24457136587117,Data.p0133,true⟩) 5031355000094554750786 5031357655468183080576 24457628387934 24457640605105 = true :=
  finish (i:=2181) mask leaf
end Psi094.Range34.Chunks.C0133
