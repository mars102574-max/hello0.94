import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1480
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7398752256
theorem step0 : Link 7398752256 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7398752256 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7398752256 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7398752256 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7398752256 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7398752256 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7398752256 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7398752256 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7398752256 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7398752256 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7398752256 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3528 (select marks 9) ⟨8134999443856313792448,8135004028732946811835,24985928554306,24985946284693,Data.p1480,true⟩) 8137307883199346639417 8137312469747607148356 24986240160582 24986257895065 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3528 ⟨8134999443856313792448,8135004028732946811835,24985928554306,24985946284693,Data.p1480,true⟩) 8137307883199346639417 8137312469747607148356 24986240160582 24986257895065 = true :=
  finish (i:=3528) mask leaf

end Psi094.Range34.Chunks.C1480
