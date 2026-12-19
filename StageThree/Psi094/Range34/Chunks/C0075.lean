import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0075
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4452253696
theorem step0 : Link 4452253696 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4452253696 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4452253696 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4452253696 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4452253696 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2123 (select marks 3) ⟨4895295838407170461636,4895298423630453054512,24427489044093,24427501019600,Data.p0075,true⟩) 4897602477327062933927 4897605063729084311184 24428006824391 24428018803994 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2123 ⟨4895295838407170461636,4895298423630453054512,24427489044093,24427501019600,Data.p0075,true⟩) 4897602477327062933927 4897605063729084311184 24428006824391 24428018803994 = true :=
  finish (i:=2123) mask leaf
end Psi094.Range34.Chunks.C0075
