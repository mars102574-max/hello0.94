import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0301
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4926210048
theorem step0 : Link 4926210048 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4926210048 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4926210048 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4926210048 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4926210048 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4926210048 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4926210048 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4926210048 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4926210048 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2349 (select marks 7) ⟨5416420173121814277011,5416423033630216234915,24538714561615,24538727462818,Data.p0301,true⟩) 5418725754574196170322 5418728616337875574103 24539182536016 24539195441315 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2349 ⟨5416420173121814277011,5416423033630216234915,24538714561615,24538727462818,Data.p0301,true⟩) 5418725754574196170322 5418728616337875574103 24539182536016 24539195441315 = true :=
  finish (i:=2349) mask leaf

end Psi094.Range34.Chunks.C0301
