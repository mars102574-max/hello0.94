import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0696
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5754585088
theorem step0 : Link 5754585088 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5754585088 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5754585088 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5754585088 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5754585088 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5754585088 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5754585088 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5754585088 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5754585088 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2744 (select marks 7) ⟨6327259407276168245046,6327262791352357144126,24709607381684,24709621900807,Data.p0696,true⟩) 6329561508840924983171 6329564894306597865230 24710008002856 24710022526075 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2744 ⟨6327259407276168245046,6327262791352357144126,24709607381684,24709621900807,Data.p0696,true⟩) 6329561508840924983171 6329564894306597865230 24710008002856 24710022526075 = true :=
  finish (i:=2744) mask leaf

end Psi094.Range34.Chunks.C0696
