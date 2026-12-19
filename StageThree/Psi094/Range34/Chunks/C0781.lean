import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0781
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5932843008
theorem step0 : Link 5932843008 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5932843008 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5932843008 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5932843008 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5932843008 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5932843008 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5932843008 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5932843008 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5932843008 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2829 (select marks 7) ⟨6523226342955866191467,6523229846646675612058,24743149512082,24743164379365,Data.p0781,true⟩) 6525532855606530187099 6525536360719048239992 24743538098256 24743552969635 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2829 ⟨6523226342955866191467,6523229846646675612058,24743149512082,24743164379365,Data.p0781,true⟩) 6525532855606530187099 6525536360719048239992 24743538098256 24743552969635 = true :=
  finish (i:=2829) mask leaf

end Psi094.Range34.Chunks.C0781
