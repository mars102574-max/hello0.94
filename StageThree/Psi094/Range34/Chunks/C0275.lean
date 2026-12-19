import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0275
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4871684096
theorem step0 : Link 4871684096 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4871684096 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4871684096 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4871684096 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4871684096 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4871684096 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4871684096 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4871684096 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4871684096 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2323 (select marks 7) ⟨5356465708416263179697,5356468536299502377023,24526476784242,24526489578949,Data.p0275,true⟩) 5358772825952521337122 5358775655082961768283 24526949995316 24526962794119 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2323 ⟨5356465708416263179697,5356468536299502377023,24526476784242,24526489578949,Data.p0275,true⟩) 5358772825952521337122 5358775655082961768283 24526949995316 24526962794119 = true :=
  finish (i:=2323) mask leaf

end Psi094.Range34.Chunks.C0275
