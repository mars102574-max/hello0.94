import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0821
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6016729088
theorem step0 : Link 6016729088 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6016729088 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6016729088 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6016729088 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6016729088 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6016729088 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6016729088 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6016729088 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6016729088 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2869 (select marks 7) ⟨6615470204784282262146,6615473765704214303439,24758586824596,24758601855719,Data.p0821,true⟩) 6617771855075487329305 6617775417428343664892 24758969993957 24758985029176 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2869 ⟨6615470204784282262146,6615473765704214303439,24758586824596,24758601855719,Data.p0821,true⟩) 6617771855075487329305 6617775417428343664892 24758969993957 24758985029176 = true :=
  finish (i:=2869) mask leaf

end Psi094.Range34.Chunks.C0821
