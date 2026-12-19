import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0484
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5309988864
theorem step0 : Link 5309988864 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5309988864 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5309988864 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5309988864 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5309988864 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5309988864 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5309988864 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5309988864 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5309988864 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2532 (select marks 7) ⟨5838388918685702693604,5838392014960317181304,24621199250549,24621212901320,Data.p0484,true⟩) 5840695157460143865519 5840698255053376571295 24621633408642 24621647063509 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2532 ⟨5838388918685702693604,5838392014960317181304,24621199250549,24621212901320,Data.p0484,true⟩) 5840695157460143865519 5840698255053376571295 24621633408642 24621647063509 = true :=
  finish (i:=2532) mask leaf

end Psi094.Range34.Chunks.C0484
