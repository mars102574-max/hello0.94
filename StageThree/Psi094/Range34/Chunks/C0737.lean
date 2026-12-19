import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0737
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5840568320
theorem step0 : Link 5840568320 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5840568320 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5840568320 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5840568320 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5840568320 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5840568320 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5840568320 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5840568320 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5840568320 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2785 (select marks 7) ⟨6421782786320089499823,6421786227733913162746,24725914316333,24725929003392,Data.p0737,true⟩) 6424083559204870665353 6424087002112506380435 24726309040699 24726323731854 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2785 ⟨6421782786320089499823,6421786227733913162746,24725914316333,24725929003392,Data.p0737,true⟩) 6424083559204870665353 6424087002112506380435 24726309040699 24726323731854 = true :=
  finish (i:=2785) mask leaf

end Psi094.Range34.Chunks.C0737
