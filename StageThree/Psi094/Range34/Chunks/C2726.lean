import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2726
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 10011803648
theorem step0 : Link 10011803648 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 10011803648 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 10011803648 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 10011803648 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 10011803648 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 10011803648 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 10011803648 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 10011803648 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 10011803648 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 10011803648 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 10011803648 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4774 (select marks 9) ⟨11008150205983513205670,11008157151108842349520,25318476423242,25318499257245,Data.p2726,true⟩) 11010459502063702265628 11010466449313588438173 25318706709035 25318729547134 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4774 ⟨11008150205983513205670,11008157151108842349520,25318476423242,25318499257245,Data.p2726,true⟩) 11010459502063702265628 11010466449313588438173 25318706709035 25318729547134 = true :=
  finish (i:=4774) mask leaf

end Psi094.Range34.Chunks.C2726
