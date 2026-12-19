import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0580
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5511315456
theorem step0 : Link 5511315456 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5511315456 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5511315456 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5511315456 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5511315456 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5511315456 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5511315456 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5511315456 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5511315456 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2628 (select marks 7) ⟨6059733814557296603459,6059737039173060022932,24662115794436,24662129838423,Data.p0580,true⟩) 6062033453023020819949 6062036678986597245060 24662534095794 24662548143877 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2628 ⟨6059733814557296603459,6059737039173060022932,24662115794436,24662129838423,Data.p0580,true⟩) 6062033453023020819949 6062036678986597245060 24662534095794 24662548143877 = true :=
  finish (i:=2628) mask leaf

end Psi094.Range34.Chunks.C0580
