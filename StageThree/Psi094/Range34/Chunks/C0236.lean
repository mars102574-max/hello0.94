import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0236
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4789895168
theorem step0 : Link 4789895168 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4789895168 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4789895168 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4789895168 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4789895168 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2284 (select marks 3) ⟨5266550230005498566474,5266553009498309572467,24507860870670,24507873505633,Data.p0236,true⟩) 5268853660671445450417 5268856441396135832752 24508342160242 24508354799301 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2284 ⟨5266550230005498566474,5266553009498309572467,24507860870670,24507873505633,Data.p0236,true⟩) 5268853660671445450417 5268856441396135832752 24508342160242 24508354799301 = true :=
  finish (i:=2284) mask leaf
end Psi094.Range34.Chunks.C0236
