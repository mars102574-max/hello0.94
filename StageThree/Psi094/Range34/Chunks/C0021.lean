import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0021
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4339007488
theorem step0 : Link 4339007488 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4339007488 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4339007488 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4339007488 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4339007488 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2069 (select marks 3) ⟨4770788341802683011041,4770790863867828395058,24399160496205,24399172250528,Data.p0021,true⟩) 4773099150419462217037 4773101673647155999567 24399691787151 24399703545570 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2069 ⟨4770788341802683011041,4770790863867828395058,24399160496205,24399172250528,Data.p0021,true⟩) 4773099150419462217037 4773101673647155999567 24399691787151 24399703545570 = true :=
  finish (i:=2069) mask leaf
end Psi094.Range34.Chunks.C0021
