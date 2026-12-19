import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0195
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4703911936
theorem step0 : Link 4703911936 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4703911936 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4703911936 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4703911936 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4703911936 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2243 (select marks 3) ⟨5172012682462983631373,5172015411689435070939,24487944377835,24487956844862,Data.p0195,true⟩) 5174322714579935901674 5174325445027768879342 24488434463040 24488446934163 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2243 ⟨5172012682462983631373,5172015411689435070939,24487944377835,24487956844862,Data.p0195,true⟩) 5174322714579935901674 5174325445027768879342 24488434463040 24488446934163 = true :=
  finish (i:=2243) mask leaf
end Psi094.Range34.Chunks.C0195
