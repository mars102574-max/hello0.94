import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0160
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4630511616
theorem step0 : Link 4630511616 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4630511616 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4630511616 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4630511616 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4630511616 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2208 (select marks 3) ⟨5091304650257996706859,5091307336940630388163,24470652304489,24470664628156,Data.p0160,true⟩) 5093608030884726954563 5093610718816029697522 24471150156531 24471162484294 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2208 ⟨5091304650257996706859,5091307336940630388163,24470652304489,24470664628156,Data.p0160,true⟩) 5093608030884726954563 5093610718816029697522 24471150156531 24471162484294 = true :=
  finish (i:=2208) mask leaf
end Psi094.Range34.Chunks.C0160
