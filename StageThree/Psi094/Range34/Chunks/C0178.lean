import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0178
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4668260352
theorem step0 : Link 4668260352 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4668260352 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4668260352 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4668260352 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4668260352 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2226 (select marks 3) ⟨5132797083549439229435,5132799792093708235257,24479579332109,24479591729504,Data.p0178,true⟩) 5135100084366815347959 5135102794122956652020 24480073159274 24480085560765 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2226 ⟨5132797083549439229435,5132799792093708235257,24479579332109,24479591729504,Data.p0178,true⟩) 5135100084366815347959 5135102794122956652020 24480073159274 24480085560765 = true :=
  finish (i:=2226) mask leaf
end Psi094.Range34.Chunks.C0178
