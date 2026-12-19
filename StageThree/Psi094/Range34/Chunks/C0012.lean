import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0012
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4320133120
theorem step0 : Link 4320133120 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4320133120 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4320133120 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4320133120 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4320133120 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2060 (select marks 3) ⟨4750023875656139251317,4750026387290094811502,24394367289575,24394379007034,Data.p0012,true⟩) 4752323460218271384553 4752325973006088479473 24394900901139 24394912622694 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2060 ⟨4750023875656139251317,4750026387290094811502,24394367289575,24394379007034,Data.p0012,true⟩) 4752323460218271384553 4752325973006088479473 24394900901139 24394912622694 = true :=
  finish (i:=2060) mask leaf
end Psi094.Range34.Chunks.C0012
