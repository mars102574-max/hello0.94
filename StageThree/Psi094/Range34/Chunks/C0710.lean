import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0710
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5783945216
theorem step0 : Link 5783945216 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5783945216 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5783945216 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5783945216 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5783945216 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5783945216 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5783945216 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5783945216 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5783945216 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2758 (select marks 7) ⟨6359524914642337966740,6359528318225015680687,24715202837932,24715217414399,Data.p0710,true⟩) 6361829774179437952552 6361833179157949502166 24715601425850 24715616006413 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2758 ⟨6359524914642337966740,6359528318225015680687,24715202837932,24715217414399,Data.p0710,true⟩) 6361829774179437952552 6361833179157949502166 24715601425850 24715616006413 = true :=
  finish (i:=2758) mask leaf

end Psi094.Range34.Chunks.C0710
