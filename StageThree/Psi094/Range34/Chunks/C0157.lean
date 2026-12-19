import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0157
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4624220160
theorem step0 : Link 4624220160 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4624220160 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4624220160 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4624220160 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4624220160 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2205 (select marks 3) ⟨5084382554684923295471,5084385237745505469042,24469157394372,24469169705751,Data.p0157,true⟩) 5086693543258257735254 5086696227527748610295 24469655923616 24469668239091 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2205 ⟨5084382554684923295471,5084385237745505469042,24469157394372,24469169705751,Data.p0157,true⟩) 5086693543258257735254 5086696227527748610295 24469655923616 24469668239091 = true :=
  finish (i:=2205) mask leaf
end Psi094.Range34.Chunks.C0157
