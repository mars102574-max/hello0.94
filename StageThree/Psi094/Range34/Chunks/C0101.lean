import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0101
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4506779648
theorem step0 : Link 4506779648 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4506779648 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4506779648 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4506779648 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4506779648 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2149 (select marks 3) ⟨4955251744108899577079,4955254360081258085695,24440872714359,24440884796362,Data.p0101,true⟩) 4957554293878450549830 4957556911036270425225 24441384231640 24441396317739 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2149 ⟨4955251744108899577079,4955254360081258085695,24440872714359,24440884796362,Data.p0101,true⟩) 4957554293878450549830 4957556911036270425225 24441384231640 24441396317739 = true :=
  finish (i:=2149) mask leaf
end Psi094.Range34.Chunks.C0101
