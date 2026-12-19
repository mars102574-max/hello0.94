import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0738
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5842665472
theorem step0 : Link 5842665472 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5842665472 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5842665472 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5842665472 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5842665472 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5842665472 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5842665472 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5842665472 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5842665472 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2786 (select marks 7) ⟨6424083559204870665353,6424087002112506380435,24726309040699,24726323731854,Data.p0738,true⟩) 6426382592682810883359 6426386036992630047173 24726703623401 24726718318652 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2786 ⟨6424083559204870665353,6424087002112506380435,24726309040699,24726323731854,Data.p0738,true⟩) 6426382592682810883359 6426386036992630047173 24726703623401 24726718318652 = true :=
  finish (i:=2786) mask leaf

end Psi094.Range34.Chunks.C0738
