import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0094
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4492099584
theorem step0 : Link 4492099584 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4492099584 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4492099584 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4492099584 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4492099584 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2142 (select marks 3) ⟨4939101227058149624366,4939103834724946623090,24437285414658,24437297467989,Data.p0094,true⟩) 4941401520641162657113 4941404129489894397385 24437798603183 24437810660610 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2142 ⟨4939101227058149624366,4939103834724946623090,24437285414658,24437297467989,Data.p0094,true⟩) 4941401520641162657113 4941404129489894397385 24437798603183 24437810660610 = true :=
  finish (i:=2142) mask leaf
end Psi094.Range34.Chunks.C0094
