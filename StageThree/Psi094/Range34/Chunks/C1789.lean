import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1789
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8046772224
theorem step0 : Link 8046772224 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8046772224 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8046772224 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8046772224 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8046772224 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8046772224 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8046772224 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8046772224 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8046772224 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8046772224 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8046772224 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3837 (select marks 9) ⟨8847508514292975140821,8847513633250413455254,25078242412458,25078261408509,Data.p1789,true⟩) 8849811261842344849959 8849816382569919045466 25078528927624 25078547927771 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3837 ⟨8847508514292975140821,8847513633250413455254,25078242412458,25078261408509,Data.p1789,true⟩) 8849811261842344849959 8849816382569919045466 25078528927624 25078547927771 = true :=
  finish (i:=3837) mask leaf

end Psi094.Range34.Chunks.C1789
