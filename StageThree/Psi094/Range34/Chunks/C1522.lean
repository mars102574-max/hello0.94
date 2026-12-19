import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1522
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7486832640
theorem step0 : Link 7486832640 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7486832640 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7486832640 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7486832640 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7486832640 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7486832640 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7486832640 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7486832640 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7486832640 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7486832640 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7486832640 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3570 (select marks 9) ⟨8231853059016903675772,8231857714615080361534,24998940572338,24998958474757,Data.p1522,true⟩) 8234160475420095146794 8234165132704384347028 24999248513142 24999266419657 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3570 ⟨8231853059016903675772,8231857714615080361534,24998940572338,24998958474757,Data.p1522,true⟩) 8234160475420095146794 8234165132704384347028 24999248513142 24999266419657 = true :=
  finish (i:=3570) mask leaf

end Psi094.Range34.Chunks.C1522
