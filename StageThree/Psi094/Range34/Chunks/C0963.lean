import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0963
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6314524672
theorem step0 : Link 6314524672 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6314524672 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6314524672 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6314524672 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6314524672 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6314524672 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6314524672 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6314524672 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6314524672 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3011 (select marks 7) ⟨6942925717287031049219,6942929485852907494320,24811702461000,24811718073755,Data.p0963,true⟩) 6945226027125542000133 6945229797172122221235 24812067562812 24812083179663 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3011 ⟨6942925717287031049219,6942929485852907494320,24811702461000,24811718073755,Data.p0963,true⟩) 6945226027125542000133 6945229797172122221235 24812067562812 24812083179663 = true :=
  finish (i:=3011) mask leaf

end Psi094.Range34.Chunks.C0963
