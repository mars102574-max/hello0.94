import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1939
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8361345024
theorem step0 : Link 8361345024 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8361345024 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8361345024 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8361345024 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8361345024 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8361345024 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8361345024 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8361345024 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8361345024 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8361345024 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8361345024 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3987 (select marks 9) ⟨9193411696839599566510,9193417087493289921870,25120406388332,25120425998783,Data.p1939,true⟩) 9195720475801286348464 9195725868282270807417 25120682125400 25120701739947 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3987 ⟨9193411696839599566510,9193417087493289921870,25120406388332,25120425998783,Data.p1939,true⟩) 9195720475801286348464 9195725868282270807417 25120682125400 25120701739947 = true :=
  finish (i:=3987) mask leaf

end Psi094.Range34.Chunks.C1939
