import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0647
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5651824640
theorem step0 : Link 5651824640 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5651824640 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5651824640 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5651824640 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5651824640 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5651824640 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5651824640 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5651824640 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5651824640 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2695 (select marks 7) ⟨6214250056553179541483,6214253372589882600097,24689795947283,24689810265702,Data.p0647,true⟩) 6216554658164001588912 6216557975574702316922 24690203851173 24690218173688 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2695 ⟨6214250056553179541483,6214253372589882600097,24689795947283,24689810265702,Data.p0647,true⟩) 6216554658164001588912 6216557975574702316922 24690203851173 24690218173688 = true :=
  finish (i:=2695) mask leaf

end Psi094.Range34.Chunks.C0647
