import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0970
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6329204736
theorem step0 : Link 6329204736 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6329204736 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6329204736 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6329204736 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6329204736 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6329204736 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6329204736 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6329204736 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6329204736 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3018 (select marks 7) ⟨6959064219635505636632,6959067998603642752446,24814255631372,24814271272799,Data.p0970,true⟩) 6961366230216632463757 6961370010670135871896 24814619886493 24814635532016 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3018 ⟨6959064219635505636632,6959067998603642752446,24814255631372,24814271272799,Data.p0970,true⟩) 6961366230216632463757 6961370010670135871896 24814619886493 24814635532016 = true :=
  finish (i:=3018) mask leaf

end Psi094.Range34.Chunks.C0970
