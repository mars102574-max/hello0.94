import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0895
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6171918336
theorem step0 : Link 6171918336 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6171918336 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6171918336 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6171918336 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6171918336 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6171918336 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6171918336 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6171918336 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6171918336 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2943 (select marks 7) ⟨6786110716441423715015,6786114384728582886338,24786586728459,24786602062686,Data.p0895,true⟩) 6788418712032404879096 6788422381782396628054 24786960264822 24786975603145 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2943 ⟨6786110716441423715015,6786114384728582886338,24786586728459,24786602062686,Data.p0895,true⟩) 6788418712032404879096 6788422381782396628054 24786960264822 24786975603145 = true :=
  finish (i:=2943) mask leaf

end Psi094.Range34.Chunks.C0895
