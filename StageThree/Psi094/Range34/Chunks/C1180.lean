import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1180
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6769606656
theorem step0 : Link 6769606656 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6769606656 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6769606656 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6769606656 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6769606656 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6769606656 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6769606656 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6769606656 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6769606656 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3228 (select marks 7) ⟨7443282073436855714096,7443286173372664881765,24888217482533,24888233984120,Data.p1180,true⟩) 7445587646532928414843 7445591748029548093790 24888558044260 24888574549943 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3228 ⟨7443282073436855714096,7443286173372664881765,24888217482533,24888233984120,Data.p1180,true⟩) 7445587646532928414843 7445591748029548093790 24888558044260 24888574549943 = true :=
  finish (i:=3228) mask leaf

end Psi094.Range34.Chunks.C1180
