import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1907
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8294236160
theorem step0 : Link 8294236160 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8294236160 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8294236160 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8294236160 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8294236160 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8294236160 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8294236160 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8294236160 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8294236160 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8294236160 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8294236160 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3955 (select marks 9) ⟨9119624404103026476069,9119629735793402143431,25111546090817,25111565570196,Data.p1907,true⟩) 9121933724872888035535 9121939058392446873118 25111824058620 25111843542095 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3955 ⟨9119624404103026476069,9119629735793402143431,25111546090817,25111565570196,Data.p1907,true⟩) 9121933724872888035535 9121939058392446873118 25111824058620 25111843542095 = true :=
  finish (i:=3955) mask leaf

end Psi094.Range34.Chunks.C1907
