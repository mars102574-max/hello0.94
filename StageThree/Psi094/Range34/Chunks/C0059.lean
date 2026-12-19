import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0059
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4418699264
theorem step0 : Link 4418699264 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4418699264 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4418699264 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4418699264 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4418699264 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2107 (select marks 3) ⟨4858419998930101888492,4858422565355129569532,24419171225010,24419183134981,Data.p0059,true⟩) 4860727122415056416741 4860729690013655315254 24419692936282 24419704850349 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2107 ⟨4858419998930101888492,4858422565355129569532,24419171225010,24419183134981,Data.p0059,true⟩) 4860727122415056416741 4860729690013655315254 24419692936282 24419704850349 = true :=
  finish (i:=2107) mask leaf
end Psi094.Range34.Chunks.C0059
