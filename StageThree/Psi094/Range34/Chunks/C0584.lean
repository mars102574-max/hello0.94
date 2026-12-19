import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0584
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5519704064
theorem step0 : Link 5519704064 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5519704064 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5519704064 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5519704064 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5519704064 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5519704064 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5519704064 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5519704064 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5519704064 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2632 (select marks 7) ⟨6068953960554315339770,6068957190576378487781,24663788045864,24663802106235,Data.p0584,true⟩) 6071259513985498620398 6071262745360304205213 24664205711620 24664219776087 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2632 ⟨6068953960554315339770,6068957190576378487781,24663788045864,24663802106235,Data.p0584,true⟩) 6071259513985498620398 6071262745360304205213 24664205711620 24664219776087 = true :=
  finish (i:=2632) mask leaf

end Psi094.Range34.Chunks.C0584
