import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0819
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6012534784
theorem step0 : Link 6012534784 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6012534784 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6012534784 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6012534784 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6012534784 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6012534784 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6012534784 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6012534784 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6012534784 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2867 (select marks 7) ⟨6610861254778245737010,6610864812829558560487,24757820085041,24757835107972,Data.p0819,true⟩) 6613164851597341583825 6613168411082394296520 24758203521656 24758218548683 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2867 ⟨6610861254778245737010,6610864812829558560487,24757820085041,24757835107972,Data.p0819,true⟩) 6613164851597341583825 6613168411082394296520 24758203521656 24758218548683 = true :=
  finish (i:=2867) mask leaf

end Psi094.Range34.Chunks.C0819
