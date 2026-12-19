import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0196
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4706009088
theorem step0 : Link 4706009088 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4706009088 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4706009088 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4706009088 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4706009088 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2244 (select marks 3) ⟨5174322714579935901674,5174325445027768879342,24488434463040,24488446934163,Data.p0196,true⟩) 5176618467014053465584 5176621198676057404847 24488924329889 24488936805108 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2244 ⟨5174322714579935901674,5174325445027768879342,24488434463040,24488446934163,Data.p0196,true⟩) 5176618467014053465584 5176621198676057404847 24488924329889 24488936805108 = true :=
  finish (i:=2244) mask leaf
end Psi094.Range34.Chunks.C0196
