import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0183
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4678746112
theorem step0 : Link 4678746112 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4678746112 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4678746112 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4678746112 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4678746112 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2231 (select marks 3) ⟨5144331108520695963057,5144333823137748082672,24482046252960,24482058670835,Data.p0183,true⟩) 5146643583489410182025 5146646299325035791339 24482538973634 24482551395605 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2231 ⟨5144331108520695963057,5144333823137748082672,24482046252960,24482058670835,Data.p0183,true⟩) 5146643583489410182025 5146646299325035791339 24482538973634 24482551395605 = true :=
  finish (i:=2231) mask leaf
end Psi094.Range34.Chunks.C0183
