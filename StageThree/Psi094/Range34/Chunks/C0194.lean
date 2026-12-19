import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0194
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4701814784
theorem step0 : Link 4701814784 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4701814784 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4701814784 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4701814784 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4701814784 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2242 (select marks 3) ⟨5169709993963173513841,5169712721972467273933,24487454074092,24487466537023,Data.p0194,true⟩) 5172012682462983631373 5172015411689435070939 24487944377835 24487956844862 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2242 ⟨5169709993963173513841,5169712721972467273933,24487454074092,24487466537023,Data.p0194,true⟩) 5172012682462983631373 5172015411689435070939 24487944377835 24487956844862 = true :=
  finish (i:=2242) mask leaf
end Psi094.Range34.Chunks.C0194
