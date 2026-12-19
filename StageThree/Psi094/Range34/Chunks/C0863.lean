import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0863
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6104809472
theorem step0 : Link 6104809472 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6104809472 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6104809472 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6104809472 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6104809472 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6104809472 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6104809472 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6104809472 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6104809472 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2911 (select marks 7) ⟨6712305165846986868543,6712308787445380251606,24774566062699,24774581265854,Data.p0863,true⟩) 6714609738277541202996 6714613361325379036709 24774943704591 24774958911842 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2911 ⟨6712305165846986868543,6712308787445380251606,24774566062699,24774581265854,Data.p0863,true⟩) 6714609738277541202996 6714613361325379036709 24774943704591 24774958911842 = true :=
  finish (i:=2911) mask leaf

end Psi094.Range34.Chunks.C0863
