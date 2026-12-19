import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0300
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4924112896
theorem step0 : Link 4924112896 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4924112896 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4924112896 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4924112896 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4924112896 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4924112896 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4924112896 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4924112896 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4924112896 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2348 (select marks 7) ⟨5414115040560414721372,5414117899814126381183,24538246387947,24538259285054,Data.p0300,true⟩) 5416420173121814277011 5416423033630216234915 24538714561615 24538727462818 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2348 ⟨5414115040560414721372,5414117899814126381183,24538246387947,24538259285054,Data.p0300,true⟩) 5416420173121814277011 5416423033630216234915 24538714561615 24538727462818 = true :=
  finish (i:=2348) mask leaf

end Psi094.Range34.Chunks.C0300
