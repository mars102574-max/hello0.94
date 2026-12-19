import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0081
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4464836608
theorem step0 : Link 4464836608 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4464836608 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4464836608 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4464836608 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4464836608 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2129 (select marks 3) ⟨4909135500653118650131,4909138092953860313256,24430592074667,24430604074750,Data.p0081,true⟩) 4911440954467242769232 4911443547948159047336 24431108396078 24431120400257 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2129 ⟨4909135500653118650131,4909138092953860313256,24430592074667,24430604074750,Data.p0081,true⟩) 4911440954467242769232 4911443547948159047336 24431108396078 24431120400257 = true :=
  finish (i:=2129) mask leaf
end Psi094.Range34.Chunks.C0081
