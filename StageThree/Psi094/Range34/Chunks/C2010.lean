import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2010
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8510242816
theorem step0 : Link 8510242816 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8510242816 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8510242816 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8510242816 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8510242816 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8510242816 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8510242816 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8510242816 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8510242816 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8510242816 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8510242816 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4058 (select marks 9) ⟨9357115498047763755363,9357121019886670305033,25139813878878,25139833780145,Data.p2010,true⟩) 9359422528318240869761 9359428052015483064292 25140084792115 25140104697478 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4058 ⟨9357115498047763755363,9357121019886670305033,25139813878878,25139833780145,Data.p2010,true⟩) 9359422528318240869761 9359428052015483064292 25140084792115 25140104697478 = true :=
  finish (i:=4058) mask leaf

end Psi094.Range34.Chunks.C2010
