import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0074
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4450156544
theorem step0 : Link 4450156544 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4450156544 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4450156544 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4450156544 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4450156544 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2122 (select marks 3) ⟨4892992643754761791071,4892995227801404345235,24426971019845,24426982991256,Data.p0074,true⟩) 4895295838407170461636 4895298423630453054512 24427489044093 24427501019600 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2122 ⟨4892992643754761791071,4892995227801404345235,24426971019845,24426982991256,Data.p0074,true⟩) 4895295838407170461636 4895298423630453054512 24427489044093 24427501019600 = true :=
  finish (i:=2122) mask leaf
end Psi094.Range34.Chunks.C0074
