import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0377
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5085593600
theorem step0 : Link 5085593600 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5085593600 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5085593600 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5085593600 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5085593600 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5085593600 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5085593600 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5085593600 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5085593600 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2425 (select marks 7) ⟨5591654803680914829563,5591657760628918831495,24573724824147,24573738036646,Data.p0377,true⟩) 5593963157819618871030 5593966116050535251717 24574178135074 24574191351669 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2425 ⟨5591654803680914829563,5591657760628918831495,24573724824147,24573738036646,Data.p0377,true⟩) 5593963157819618871030 5593966116050535251717 24574178135074 24574191351669 = true :=
  finish (i:=2425) mask leaf

end Psi094.Range34.Chunks.C0377
