import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0555
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5458886656
theorem step0 : Link 5458886656 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5458886656 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5458886656 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5458886656 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5458886656 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5458886656 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5458886656 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5458886656 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5458886656 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2603 (select marks 7) ⟨6002093576687276199598,6002096767630170155925,24651606202482,24651620144069,Data.p0555,true⟩) 6004405830865962913860 6004409023155470503909 24652028520585 24652042466268 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2603 ⟨6002093576687276199598,6002096767630170155925,24651606202482,24651620144069,Data.p0555,true⟩) 6004405830865962913860 6004409023155470503909 24652028520585 24652042466268 = true :=
  finish (i:=2603) mask leaf

end Psi094.Range34.Chunks.C0555
