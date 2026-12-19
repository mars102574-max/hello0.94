import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0241
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4800380928
theorem step0 : Link 4800380928 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4800380928 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4800380928 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4800380928 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4800380928 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2289 (select marks 3) ⟨5278077908480276759854,5278080694141523232699,24510265214520,24510277869963,Data.p0241,true⟩) 5280388905936985924658 5280391692835875071481 24510745453010 24510758112549 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2289 ⟨5278077908480276759854,5278080694141523232699,24510265214520,24510277869963,Data.p0241,true⟩) 5280388905936985924658 5280391692835875071481 24510745453010 24510758112549 = true :=
  finish (i:=2289) mask leaf
end Psi094.Range34.Chunks.C0241
