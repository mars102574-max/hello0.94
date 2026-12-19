import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0099
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4502585344
theorem step0 : Link 4502585344 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4502585344 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4502585344 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4502585344 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4502585344 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2147 (select marks 3) ⟨4950642157658107844721,4950644771258245188027,24439848965335,24439861039146,Data.p0099,true⟩) 4952948362633857121745 4952950977420665041126 24440360958999 24440373036906 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2147 ⟨4950642157658107844721,4950644771258245188027,24439848965335,24439861039146,Data.p0099,true⟩) 4952948362633857121745 4952950977420665041126 24440360958999 24440373036906 = true :=
  finish (i:=2147) mask leaf
end Psi094.Range34.Chunks.C0099
