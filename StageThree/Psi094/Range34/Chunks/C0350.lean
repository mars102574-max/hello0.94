import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0350
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5028970496
theorem step0 : Link 5028970496 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5028970496 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5028970496 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5028970496 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5028970496 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5028970496 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5028970496 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5028970496 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5028970496 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2398 (select marks 7) ⟨5529415599986033732719,5529418522473429222728,24561414244261,24561427346168,Data.p0350,true⟩) 5531722503218576726341 5531725426978793274663 24561872658159 24561885764162 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2398 ⟨5529415599986033732719,5529418522473429222728,24561414244261,24561427346168,Data.p0350,true⟩) 5531722503218576726341 5531725426978793274663 24561872658159 24561885764162 = true :=
  finish (i:=2398) mask leaf

end Psi094.Range34.Chunks.C0350
