import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1071
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6541017088
theorem step0 : Link 6541017088 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6541017088 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6541017088 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6541017088 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6541017088 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6541017088 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6541017088 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6541017088 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6541017088 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3119 (select marks 7) ⟨7191935353089430380814,7191939284292904637116,24850449187409,24850465242532,Data.p1071,true⟩) 7194233191025854655281 7194237123745898579344 24850801648966 24850817708185 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3119 ⟨7191935353089430380814,7191939284292904637116,24850449187409,24850465242532,Data.p1071,true⟩) 7194233191025854655281 7194237123745898579344 24850801648966 24850817708185 = true :=
  finish (i:=3119) mask leaf

end Psi094.Range34.Chunks.C1071
