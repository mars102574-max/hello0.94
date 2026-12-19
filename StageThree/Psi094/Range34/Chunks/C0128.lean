import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0128
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4563402752
theorem step0 : Link 4563402752 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4563402752 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4563402752 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4563402752 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4563402752 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2176 (select marks 3) ⟨5017513315803064226174,5017515963990123900602,24454600833122,24454613025717,Data.p0128,true⟩) 5019818919367071501172 5019821568750341481106 24455106004876 24455118201567 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2176 ⟨5017513315803064226174,5017515963990123900602,24454600833122,24454613025717,Data.p0128,true⟩) 5019818919367071501172 5019821568750341481106 24455106004876 24455118201567 = true :=
  finish (i:=2176) mask leaf
end Psi094.Range34.Chunks.C0128
