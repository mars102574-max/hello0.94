import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0870
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6119489536
theorem step0 : Link 6119489536 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6119489536 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6119489536 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6119489536 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6119489536 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6119489536 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6119489536 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6119489536 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6119489536 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2918 (select marks 7) ⟨6728444698975346057497,6728448330730445679216,24777206836126,24777222067953,Data.p0870,true⟩) 6730750755908668813572 6730754389116600490289 24777583572241 24777598808164 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2918 ⟨6728444698975346057497,6728448330730445679216,24777206836126,24777222067953,Data.p0870,true⟩) 6730750755908668813572 6730754389116600490289 24777583572241 24777598808164 = true :=
  finish (i:=2918) mask leaf

end Psi094.Range34.Chunks.C0870
