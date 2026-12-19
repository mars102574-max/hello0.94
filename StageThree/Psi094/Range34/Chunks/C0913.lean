import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0913
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6209667072
theorem step0 : Link 6209667072 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6209667072 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6209667072 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6209667072 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6209667072 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6209667072 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6209667072 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6209667072 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6209667072 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2961 (select marks 7) ⟨6827634898048422503479,6827638592701240259410,24793291043470,24793306451425,Data.p0913,true⟩) 6829943815359391291753 6829947511481953902786 24793662309463 24793677721514 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2961 ⟨6827634898048422503479,6827638592701240259410,24793291043470,24793306451425,Data.p0913,true⟩) 6829943815359391291753 6829947511481953902786 24793662309463 24793677721514 = true :=
  finish (i:=2961) mask leaf

end Psi094.Range34.Chunks.C0913
