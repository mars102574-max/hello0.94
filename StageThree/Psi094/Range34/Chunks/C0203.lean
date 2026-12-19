import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0203
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4720689152
theorem step0 : Link 4720689152 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4720689152 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4720689152 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4720689152 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4720689152 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2251 (select marks 3) ⟨5190462922695724347044,5190465661686914211121,24491858956489,24491871456284,Data.p0203,true⟩) 5192765792693356887322 5192768532904863313472 24492347300309 24492359804200 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2251 ⟨5190462922695724347044,5190465661686914211121,24491858956489,24491871456284,Data.p0203,true⟩) 5192765792693356887322 5192768532904863313472 24492347300309 24492359804200 = true :=
  finish (i:=2251) mask leaf
end Psi094.Range34.Chunks.C0203
