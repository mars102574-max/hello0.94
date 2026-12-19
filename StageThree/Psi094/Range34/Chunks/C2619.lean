import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2619
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9787408384
theorem step0 : Link 9787408384 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9787408384 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9787408384 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9787408384 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9787408384 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9787408384 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9787408384 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9787408384 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9787408384 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9787408384 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9787408384 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4667 (select marks 9) ⟨10761409905773963075921,10761416626220263236500,25293552898022,25293575293753,Data.p2619,true⟩) 10763714045345689971156 10763720767871822786532 25293788463056 25293810862883 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4667 ⟨10761409905773963075921,10761416626220263236500,25293552898022,25293575293753,Data.p2619,true⟩) 10763714045345689971156 10763720767871822786532 25293788463056 25293810862883 = true :=
  finish (i:=4667) mask leaf

end Psi094.Range34.Chunks.C2619
