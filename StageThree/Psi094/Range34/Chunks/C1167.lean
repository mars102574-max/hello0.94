import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1167
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6742343680
theorem step0 : Link 6742343680 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6742343680 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6742343680 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6742343680 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6742343680 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6742343680 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6742343680 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6742343680 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6742343680 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3215 (select marks 7) ⟨7413288221963950034965,7413292301621077040816,24883780553926,24883797002265,Data.p1167,true⟩) 7415595063765254458548 7415599144978354151087 24884122492527 24884138944962 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3215 ⟨7413288221963950034965,7413292301621077040816,24883780553926,24883797002265,Data.p1167,true⟩) 7415595063765254458548 7415599144978354151087 24884122492527 24884138944962 = true :=
  finish (i:=3215) mask leaf

end Psi094.Range34.Chunks.C1167
