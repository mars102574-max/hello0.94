import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0959
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6306136064
theorem step0 : Link 6306136064 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6306136064 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6306136064 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6306136064 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6306136064 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6306136064 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6306136064 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6306136064 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6306136064 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3007 (select marks 7) ⟨6933704868655825166345,6933708631287550499874,24810240840179,24810256436550,Data.p0959,true⟩) 6936012200818103611254 6936015964934207085313 24810606427581 24810622028048 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3007 ⟨6933704868655825166345,6933708631287550499874,24810240840179,24810256436550,Data.p0959,true⟩) 6936012200818103611254 6936015964934207085313 24810606427581 24810622028048 = true :=
  finish (i:=3007) mask leaf

end Psi094.Range34.Chunks.C0959
