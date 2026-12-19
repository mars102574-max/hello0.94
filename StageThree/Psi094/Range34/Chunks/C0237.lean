import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0237
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4791992320
theorem step0 : Link 4791992320 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4791992320 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4791992320 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4791992320 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4791992320 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2285 (select marks 3) ⟨5268853660671445450417,5268856441396135832752,24508342160242,24508354799301,Data.p0237,true⟩) 5271162712244577697913 5271165494204491946439 24508823239231 24508835882386 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2285 ⟨5268853660671445450417,5268856441396135832752,24508342160242,24508354799301,Data.p0237,true⟩) 5271162712244577697913 5271165494204491946439 24508823239231 24508835882386 = true :=
  finish (i:=2285) mask leaf
end Psi094.Range34.Chunks.C0237
