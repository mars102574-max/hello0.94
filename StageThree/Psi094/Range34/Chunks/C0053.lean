import Psi094.Range34.Banks.B0

namespace Psi094.Range34.Chunks.C0053
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
def marks : List Nat := propose0 4406116352
theorem step0 : Link 4406116352 batch0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4406116352 batch1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4406116352 batch2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4406116352 batch3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel

theorem mask : Link 4406116352 bank0 0 (select marks 3) :=
  (((step0.chain step1).chain step2).chain step3)

theorem leaf : finalOK (walk 2101 (select marks 3) ⟨4844579417519790621438,4844581976911658266701,24416035748082,24416047633477,Data.p0053,true⟩) 4846887917402216616195 4846890477966314444604 24416558948905 24416570838396 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2101 ⟨4844579417519790621438,4844581976911658266701,24416035748082,24416047633477,Data.p0053,true⟩) 4846887917402216616195 4846890477966314444604 24416558948905 24416570838396 = true :=
  finish (i:=2101) mask leaf
end Psi094.Range34.Chunks.C0053
