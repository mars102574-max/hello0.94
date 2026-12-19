import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0818
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6010437632
theorem step0 : Link 6010437632 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6010437632 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6010437632 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6010437632 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6010437632 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6010437632 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6010437632 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6010437632 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6010437632 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2866 (select marks 7) ⟨6608554982715223203872,6608558539332387120700,24757436514666,24757451533501,Data.p0818,true⟩) 6610861254778245737010 6610864812829558560487 24757820085041 24757835107972 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2866 ⟨6608554982715223203872,6608558539332387120700,24757436514666,24757451533501,Data.p0818,true⟩) 6610861254778245737010 6610864812829558560487 24757820085041 24757835107972 = true :=
  finish (i:=2866) mask leaf

end Psi094.Range34.Chunks.C0818
