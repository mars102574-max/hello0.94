import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0507
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5358223360
theorem step0 : Link 5358223360 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5358223360 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5358223360 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5358223360 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5358223360 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5358223360 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5358223360 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5358223360 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5358223360 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2555 (select marks 7) ⟨5891423199424859168011,5891426326177567085233,24631141768672,24631155513651,Data.p0507,true⟩) 5893734532044775770667 5893737660126890831270 24631572019233 24631585768308 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2555 ⟨5891423199424859168011,5891426326177567085233,24631141768672,24631155513651,Data.p0507,true⟩) 5893734532044775770667 5893737660126890831270 24631572019233 24631585768308 = true :=
  finish (i:=2555) mask leaf

end Psi094.Range34.Chunks.C0507
