import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0238
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4794089472
theorem step0 : Link 4794089472 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4794089472 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4794089472 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4794089472 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4794089472 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2286 (select marks 3) ⟨5271162712244577697913,5271165494204491946439,24508823239231,24508835882386,Data.p0238,true⟩) 5273468806780960179842 5273471589974862142076 24509304107821 24509316755072 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2286 ⟨5271162712244577697913,5271165494204491946439,24508823239231,24508835882386,Data.p0238,true⟩) 5273468806780960179842 5273471589974862142076 24509304107821 24509316755072 = true :=
  finish (i:=2286) mask leaf
end Psi094.Range34.Chunks.C0238
