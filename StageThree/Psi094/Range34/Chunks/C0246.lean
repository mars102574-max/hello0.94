import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0246
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4810866688
theorem step0 : Link 4810866688 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4810866688 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4810866688 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4810866688 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4810866688 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2294 (select marks 3) ⟨5289609229118596278547,5289612020958788214667,24512664312114,24512676988037,Data.p0246,true⟩) 5291916248781073547484 5291919041858485033672 24513143504094 24513156184113 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2294 ⟨5289609229118596278547,5289612020958788214667,24512664312114,24512676988037,Data.p0246,true⟩) 5291916248781073547484 5291919041858485033672 24513143504094 24513156184113 = true :=
  finish (i:=2294) mask leaf
end Psi094.Range34.Chunks.C0246
