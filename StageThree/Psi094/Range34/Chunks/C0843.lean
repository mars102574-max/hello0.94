import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0843
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6062866432
theorem step0 : Link 6062866432 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6062866432 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6062866432 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6062866432 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6062866432 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6062866432 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6062866432 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6062866432 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6062866432 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2891 (select marks 7) ⟨6666182653646793664065,6666186246316687329895,24766985857690,24767000978925,Data.p0843,true⟩) 6668489530307264830627 6668493124420703415878 24767366111686 24767381237017 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2891 ⟨6666182653646793664065,6666186246316687329895,24766985857690,24767000978925,Data.p0843,true⟩) 6668489530307264830627 6668493124420703415878 24767366111686 24767381237017 = true :=
  finish (i:=2891) mask leaf

end Psi094.Range34.Chunks.C0843
