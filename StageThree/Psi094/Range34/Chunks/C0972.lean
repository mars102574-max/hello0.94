import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0972
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6333399040
theorem step0 : Link 6333399040 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6333399040 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6333399040 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6333399040 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6333399040 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6333399040 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6333399040 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6333399040 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6333399040 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3020 (select marks 7) ⟨6963670594731316091431,6963674376671485490860,24814984020981,24814999670600,Data.p0972,true⟩) 6965978070128151186270 6965981853557342467614 24815348034916 24815363688631 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3020 ⟨6963670594731316091431,6963674376671485490860,24814984020981,24814999670600,Data.p0972,true⟩) 6965978070128151186270 6965981853557342467614 24815348034916 24815363688631 = true :=
  finish (i:=3020) mask leaf

end Psi094.Range34.Chunks.C0972
