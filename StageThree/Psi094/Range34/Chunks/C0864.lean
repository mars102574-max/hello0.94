import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0864
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6106906624
theorem step0 : Link 6106906624 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6106906624 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6106906624 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6106906624 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6106906624 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6106906624 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6106906624 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6106906624 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6106906624 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2912 (select marks 7) ⟨6714609738277541202996,6714613361325379036709,24774943704591,24774958911842,Data.p0864,true⟩) 6716919115098885903582 6716922739599170998757 24775321216821 24775336428168 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2912 ⟨6714609738277541202996,6714613361325379036709,24774943704591,24774958911842,Data.p0864,true⟩) 6716919115098885903582 6716922739599170998757 24775321216821 24775336428168 = true :=
  finish (i:=2912) mask leaf

end Psi094.Range34.Chunks.C0864
