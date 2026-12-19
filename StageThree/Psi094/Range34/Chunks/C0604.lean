import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0604
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5561647104
theorem step0 : Link 5561647104 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5561647104 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5561647104 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5561647104 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5561647104 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5561647104 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5561647104 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5561647104 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5561647104 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2652 (select marks 7) ⟨6115074909948732939124,6115078167097852169564,24672111363934,24672125506225,Data.p0604,true⟩) 6117382672259246607221 6117385930769334386603 24672525880447 24672540026834 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2652 ⟨6115074909948732939124,6115078167097852169564,24672111363934,24672125506225,Data.p0604,true⟩) 6117382672259246607221 6117385930769334386603 24672525880447 24672540026834 = true :=
  finish (i:=2652) mask leaf

end Psi094.Range34.Chunks.C0604
