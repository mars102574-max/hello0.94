import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0335
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4997513216
theorem step0 : Link 4997513216 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4997513216 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4997513216 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4997513216 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4997513216 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4997513216 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4997513216 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4997513216 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4997513216 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2383 (select marks 7) ⟨5494802298364076182986,5494805201795074574507,24554515001375,24554528041842,Data.p0335,true⟩) 5497108504613648137468 5497111409311922995755 24554976300206 24554989344769 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2383 ⟨5494802298364076182986,5494805201795074574507,24554515001375,24554528041842,Data.p0335,true⟩) 5497108504613648137468 5497111409311922995755 24554976300206 24554989344769 = true :=
  finish (i:=2383) mask leaf

end Psi094.Range34.Chunks.C0335
