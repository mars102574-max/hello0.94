import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0982
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6354370560
theorem step0 : Link 6354370560 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6354370560 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6354370560 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6354370560 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6354370560 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6354370560 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6354370560 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6354370560 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6354370560 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3030 (select marks 7) ⟨6986719633750221290739,6986723430582681687768,24818618748471,24818634439050,Data.p0982,true⟩) 6989020634315892993819 6989024432636096931499 24818981561227 24818997255902 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3030 ⟨6986719633750221290739,6986723430582681687768,24818618748471,24818634439050,Data.p0982,true⟩) 6989020634315892993819 6989024432636096931499 24818981561227 24818997255902 = true :=
  finish (i:=3030) mask leaf

end Psi094.Range34.Chunks.C0982
