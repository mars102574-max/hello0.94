import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0496
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5335154688
theorem step0 : Link 5335154688 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5335154688 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5335154688 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5335154688 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5335154688 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5335154688 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5335154688 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5335154688 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5335154688 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2544 (select marks 7) ⟨5866049148814626276423,5866052260995266921251,24626397867056,24626411566979,Data.p0496,true⟩) 5868355665139082921596 5868358778642606450397 24626829977624 24626843681643 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2544 ⟨5866049148814626276423,5866052260995266921251,24626397867056,24626411566979,Data.p0496,true⟩) 5868355665139082921596 5868358778642606450397 24626829977624 24626843681643 = true :=
  finish (i:=2544) mask leaf

end Psi094.Range34.Chunks.C0496
