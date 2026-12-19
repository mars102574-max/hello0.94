import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0332
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4991221760
theorem step0 : Link 4991221760 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4991221760 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4991221760 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4991221760 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4991221760 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4991221760 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4991221760 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4991221760 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4991221760 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2380 (select marks 7) ⟨5487897559182206548011,5487900458766006356366,24553129942502,24553142970681,Data.p0332,true⟩) 5490202489506779516220 5490205390411171278309 24553591822684 24553604854959 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2380 ⟨5487897559182206548011,5487900458766006356366,24553129942502,24553142970681,Data.p0332,true⟩) 5490202489506779516220 5490205390411171278309 24553591822684 24553604854959 = true :=
  finish (i:=2380) mask leaf

end Psi094.Range34.Chunks.C0332
