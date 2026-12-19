import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0875
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6129975296
theorem step0 : Link 6129975296 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6129975296 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6129975296 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6129975296 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6129975296 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6129975296 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6129975296 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6129975296 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6129975296 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2923 (select marks 7) ⟨6739999220375659093021,6740002859412162997127,24779089227161,24779104479468,Data.p0875,true⟩) 6742305725076478804864 6742309365567852380837 24779465318948 24779480575351 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2923 ⟨6739999220375659093021,6740002859412162997127,24779089227161,24779104479468,Data.p0875,true⟩) 6742305725076478804864 6742309365567852380837 24779465318948 24779480575351 = true :=
  finish (i:=2923) mask leaf

end Psi094.Range34.Chunks.C0875
