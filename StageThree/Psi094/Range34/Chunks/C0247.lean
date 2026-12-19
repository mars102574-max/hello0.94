import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0247
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4812963840
theorem step0 : Link 4812963840 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4812963840 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4812963840 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4812963840 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4812963840 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2295 (select marks 3) ⟨5291916248781073547484,5291919041858485033672,24513143504094,24513156184113,Data.p0247,true⟩) 5294228534927535010969 5294231329245327050432 24513622487320 24513635171435 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2295 ⟨5291916248781073547484,5291919041858485033672,24513143504094,24513156184113,Data.p0247,true⟩) 5294228534927535010969 5294231329245327050432 24513622487320 24513635171435 = true :=
  finish (i:=2295) mask leaf
end Psi094.Range34.Chunks.C0247
