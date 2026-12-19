import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0083
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4469030912
theorem step0 : Link 4469030912 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4469030912 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4469030912 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4469030912 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4469030912 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2131 (select marks 3) ⟨4913744771236382088693,4913747365896974023119,24431624475140,24431636483415,Data.p0083,true⟩) 4916049882685210177212 4916052478526467512735 24432140312107 24432152324478 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2131 ⟨4913744771236382088693,4913747365896974023119,24431624475140,24431636483415,Data.p0083,true⟩) 4916049882685210177212 4916052478526467512735 24432140312107 24432152324478 = true :=
  finish (i:=2131) mask leaf
end Psi094.Range34.Chunks.C0083
