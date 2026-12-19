import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0829
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6033506304
theorem step0 : Link 6033506304 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6033506304 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6033506304 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6033506304 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6033506304 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6033506304 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6033506304 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6033506304 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6033506304 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2877 (select marks 7) ⟨6633912085986229745262,6633915658395338704347,24761648447063,24761663510954,Data.p0829,true⟩) 6636211730415906755169 6636215304259802926677 24762030551133 24762045619120 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2877 ⟨6633912085986229745262,6633915658395338704347,24761648447063,24761663510954,Data.p0829,true⟩) 6636211730415906755169 6636215304259802926677 24762030551133 24762045619120 = true :=
  finish (i:=2877) mask leaf

end Psi094.Range34.Chunks.C0829
