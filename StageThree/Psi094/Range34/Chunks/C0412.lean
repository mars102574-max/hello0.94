import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0412
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5158993920
theorem step0 : Link 5158993920 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5158993920 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5158993920 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5158993920 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5158993920 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5158993920 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5158993920 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5158993920 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5158993920 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2460 (select marks 7) ⟨5672364810796780390493,5672367812924059309120,24589480547514,24589493903373,Data.p0412,true⟩) 5674666148828425176023 5674669152246721730105 24589927410170 24589940770125 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2460 ⟨5672364810796780390493,5672367812924059309120,24589480547514,24589493903373,Data.p0412,true⟩) 5674666148828425176023 5674669152246721730105 24589927410170 24589940770125 = true :=
  finish (i:=2460) mask leaf

end Psi094.Range34.Chunks.C0412
