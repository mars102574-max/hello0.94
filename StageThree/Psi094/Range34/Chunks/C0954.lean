import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0954
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6295650304
theorem step0 : Link 6295650304 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6295650304 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6295650304 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6295650304 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6295650304 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6295650304 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6295650304 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6295650304 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6295650304 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3002 (select marks 7) ⟨6922175123243964530165,6922178878347190240419,24808411077543,24808426653434,Data.p0954,true⟩) 6924481975154221296232 6924485731740300599506 24808777273755 24808792853742 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3002 ⟨6922175123243964530165,6922178878347190240419,24808411077543,24808426653434,Data.p0954,true⟩) 6924481975154221296232 6924485731740300599506 24808777273755 24808792853742 = true :=
  finish (i:=3002) mask leaf

end Psi094.Range34.Chunks.C0954
