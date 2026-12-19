import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0536
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5419040768
theorem step0 : Link 5419040768 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5419040768 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5419040768 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5419040768 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5419040768 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5419040768 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5419040768 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5419040768 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5419040768 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2584 (select marks 7) ⟨5958287896054799822039,5958291061478530709536,24643551183348,24643565047111,Data.p0536,true⟩) 5960587947815637425171 5960591114572267399472 24643976606151 24643990474010 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2584 ⟨5958287896054799822039,5958291061478530709536,24643551183348,24643565047111,Data.p0536,true⟩) 5960587947815637425171 5960591114572267399472 24643976606151 24643990474010 = true :=
  finish (i:=2584) mask leaf

end Psi094.Range34.Chunks.C0536
