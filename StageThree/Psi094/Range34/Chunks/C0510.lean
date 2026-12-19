import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0510
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5364514816
theorem step0 : Link 5364514816 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5364514816 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5364514816 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5364514816 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5364514816 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5364514816 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5364514816 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5364514816 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5364514816 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2558 (select marks 7) ⟨5898339127636250525963,5898342258367865217998,24632432015592,24632445772859,Data.p0510,true⟩) 5900643795025143138512 5900646927083411111600 24632861761656 24632875523019 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2558 ⟨5898339127636250525963,5898342258367865217998,24632432015592,24632445772859,Data.p0510,true⟩) 5900643795025143138512 5900646927083411111600 24632861761656 24632875523019 = true :=
  finish (i:=2558) mask leaf

end Psi094.Range34.Chunks.C0510
