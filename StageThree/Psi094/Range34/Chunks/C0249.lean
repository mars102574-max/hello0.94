import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0249
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4817158144
theorem step0 : Link 4817158144 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4817158144 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4817158144 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4817158144 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4817158144 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2297 (select marks 3) ⟨5296535534453436008850,5296538330009118029854,24514101261977,24514113950188,Data.p0249,true⟩) 5298837945799339563482 5298840742590797456547 24514579828245 24514592520552 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2297 ⟨5296535534453436008850,5296538330009118029854,24514101261977,24514113950188,Data.p0249,true⟩) 5298837945799339563482 5298840742590797456547 24514579828245 24514592520552 = true :=
  finish (i:=2297) mask leaf
end Psi094.Range34.Chunks.C0249
