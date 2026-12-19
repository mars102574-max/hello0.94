import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0865
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6109003776
theorem step0 : Link 6109003776 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6109003776 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6109003776 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6109003776 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6109003776 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6109003776 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6109003776 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6109003776 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6109003776 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2913 (select marks 7) ⟨6716919115098885903582,6716922739599170998757,24775321216821,24775336428168,Data.p0865,true⟩) 6719221689073277833840 6719225315022824132330 24775698599477 24775713814920 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2913 ⟨6716919115098885903582,6716922739599170998757,24775321216821,24775336428168,Data.p0865,true⟩) 6719221689073277833840 6719225315022824132330 24775698599477 24775713814920 = true :=
  finish (i:=2913) mask leaf

end Psi094.Range34.Chunks.C0865
