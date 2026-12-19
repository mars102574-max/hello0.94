import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1172
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6752829440
theorem step0 : Link 6752829440 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6752829440 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6752829440 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6752829440 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6752829440 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6752829440 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6752829440 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6752829440 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6752829440 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3220 (select marks 7) ⟨7424833149944449914043,7424837237398925104513,24885489184505,24885505653324,Data.p1172,true⟩) 7427135683184398251573 7427139772194816735227 24885830592224 24885847065139 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3220 ⟨7424833149944449914043,7424837237398925104513,24885489184505,24885505653324,Data.p1172,true⟩) 7427135683184398251573 7427139772194816735227 24885830592224 24885847065139 = true :=
  finish (i:=3220) mask leaf

end Psi094.Range34.Chunks.C1172
