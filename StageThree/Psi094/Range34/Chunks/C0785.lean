import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0785
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5941231616
theorem step0 : Link 5941231616 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5941231616 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5941231616 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5941231616 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5941231616 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5941231616 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5941231616 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5941231616 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5941231616 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2833 (select marks 7) ⟨6532440543813555184876,6532444053281879885825,24744703033453,24744717917120,Data.p0785,true⟩) 6534753857578287437501 6534757368473908491163 24745091071065 24745105958828 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2833 ⟨6532440543813555184876,6532444053281879885825,24744703033453,24744717917120,Data.p0785,true⟩) 6534753857578287437501 6534757368473908491163 24745091071065 24745105958828 = true :=
  finish (i:=2833) mask leaf

end Psi094.Range34.Chunks.C0785
