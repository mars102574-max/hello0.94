import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0880
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6140461056
theorem step0 : Link 6140461056 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6140461056 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6140461056 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6140461056 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6140461056 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6140461056 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6140461056 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6140461056 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6140461056 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2928 (select marks 7) ⟨6751523651583058497193,6751527297996763388595,24780968400965,24780983673752,Data.p0880,true⟩) 6753834729825370997608 6753838377698189523798 24781343850624 24781359127507 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2928 ⟨6751523651583058497193,6751527297996763388595,24780968400965,24780983673752,Data.p0880,true⟩) 6753834729825370997608 6753838377698189523798 24781343850624 24781359127507 = true :=
  finish (i:=2928) mask leaf

end Psi094.Range34.Chunks.C0880
