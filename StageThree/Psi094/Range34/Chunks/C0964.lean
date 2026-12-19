import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0964
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6316621824
theorem step0 : Link 6316621824 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6316621824 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6316621824 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6316621824 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6316621824 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6316621824 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6316621824 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6316621824 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6316621824 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3012 (select marks 7) ⟨6945226027125542000133,6945229797172122221235,24812067562812,24812083179663,Data.p0964,true⟩) 6947535489314010802465 6947539260848090069583 24812432543426 24812448164373 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3012 ⟨6945226027125542000133,6945229797172122221235,24812067562812,24812083179663,Data.p0964,true⟩) 6947535489314010802465 6947539260848090069583 24812432543426 24812448164373 = true :=
  finish (i:=3012) mask leaf

end Psi094.Range34.Chunks.C0964
