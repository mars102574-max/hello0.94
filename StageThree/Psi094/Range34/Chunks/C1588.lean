import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1588
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7625244672
theorem step0 : Link 7625244672 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7625244672 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7625244672 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7625244672 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7625244672 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7625244672 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7625244672 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7625244672 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7625244672 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7625244672 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7625244672 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3636 (select marks 9) ⟨8384010883011625987349,8384015650371621575747,25019081898427,25019100071182,Data.p1588,true⟩) 8386315492112483083209 8386320261177169576355 25019384250269 25019402427120 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3636 ⟨8384010883011625987349,8384015650371621575747,25019081898427,25019100071182,Data.p1588,true⟩) 8386315492112483083209 8386320261177169576355 25019384250269 25019402427120 = true :=
  finish (i:=3636) mask leaf

end Psi094.Range34.Chunks.C1588
