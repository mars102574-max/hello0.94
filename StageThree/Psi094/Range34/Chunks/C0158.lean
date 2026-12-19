import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0158
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4626317312
theorem step0 : Link 4626317312 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4626317312 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4626317312 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4626317312 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4626317312 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2206 (select marks 3) ⟨5086693543258257735254,5086696227527748610295,24469655923616,24469668239091,Data.p0158,true⟩) 5088994142557094434900 5088996828030393738606 24470154226919 24470166546490 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2206 ⟨5086693543258257735254,5086696227527748610295,24469655923616,24469668239091,Data.p0158,true⟩) 5088994142557094434900 5088996828030393738606 24470154226919 24470166546490 = true :=
  finish (i:=2206) mask leaf
end Psi094.Range34.Chunks.C0158
