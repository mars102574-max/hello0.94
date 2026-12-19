import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2074
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8644460544
theorem step0 : Link 8644460544 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8644460544 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8644460544 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8644460544 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8644460544 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8644460544 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8644460544 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8644460544 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8644460544 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8644460544 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8644460544 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4122 (select marks 9) ⟨9504703985214984301815,9504709626754047766850,25157019140142,25157039303553,Data.p2074,true⟩) 9507010443245607342455 9507016086657359575158 25157285847531 25157306015038 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4122 ⟨9504703985214984301815,9504709626754047766850,25157019140142,25157039303553,Data.p2074,true⟩) 9507010443245607342455 9507016086657359575158 25157285847531 25157306015038 = true :=
  finish (i:=4122) mask leaf

end Psi094.Range34.Chunks.C2074
