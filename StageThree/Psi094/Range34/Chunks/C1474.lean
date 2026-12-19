import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1474
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7386169344
theorem step0 : Link 7386169344 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7386169344 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7386169344 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7386169344 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7386169344 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7386169344 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7386169344 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7386169344 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7386169344 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7386169344 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7386169344 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3522 (select marks 9) ⟨8121150599649757899062,8121155174528835820646,24984057059805,24984074765616,Data.p1474,true⟩) 8123455218392430836761 8123459794933052415527 24984369196854 24984386906761 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3522 ⟨8121150599649757899062,8121155174528835820646,24984057059805,24984074765616,Data.p1474,true⟩) 8123455218392430836761 8123459794933052415527 24984369196854 24984386906761 = true :=
  finish (i:=3522) mask leaf

end Psi094.Range34.Chunks.C1474
