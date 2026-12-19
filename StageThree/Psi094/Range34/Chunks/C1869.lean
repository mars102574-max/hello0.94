import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1869
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8214544384
theorem step0 : Link 8214544384 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8214544384 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8214544384 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8214544384 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8214544384 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8214544384 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8214544384 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8214544384 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8214544384 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8214544384 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8214544384 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3917 (select marks 9) ⟨9031986293902160227965,9031991556714214326292,25100930900594,25100950224325,Data.p1869,true⟩) 9034291262474840997405 9034296527092610794776 25101211564726 25101230892553 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3917 ⟨9031986293902160227965,9031991556714214326292,25100930900594,25100950224325,Data.p1869,true⟩) 9034291262474840997405 9034296527092610794776 25101211564726 25101230892553 = true :=
  finish (i:=3917) mask leaf

end Psi094.Range34.Chunks.C1869
