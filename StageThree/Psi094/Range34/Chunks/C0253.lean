import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0253
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4825546752
theorem step0 : Link 4825546752 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4825546752 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4825546752 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4825546752 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4825546752 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2301 (select marks 3) ⟨5305744481091212896851,5305747281591657009299,24516014278515,24516026983110,Data.p0253,true⟩) 5308052379828870243927 5308055181569395638887 24516492013033 24516504721724 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2301 ⟨5305744481091212896851,5305747281591657009299,24516014278515,24516026983110,Data.p0253,true⟩) 5308052379828870243927 5308055181569395638887 24516492013033 24516504721724 = true :=
  finish (i:=2301) mask leaf
end Psi094.Range34.Chunks.C0253
