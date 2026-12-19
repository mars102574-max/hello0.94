import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0023
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4343201792
theorem step0 : Link 4343201792 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4343201792 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4343201792 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4343201792 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4343201792 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2071 (select marks 3) ⟨4775397589755594752057,4775400114139951024809,24400222821493,24400234584008,Data.p0023,true⟩) 4777700532174496285591 4777703057718124951037 24400753599483 24400765366094 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2071 ⟨4775397589755594752057,4775400114139951024809,24400222821493,24400234584008,Data.p0023,true⟩) 4777700532174496285591 4777703057718124951037 24400753599483 24400765366094 = true :=
  finish (i:=2071) mask leaf
end Psi094.Range34.Chunks.C0023
