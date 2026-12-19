import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0262
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 4844421120
theorem step0 : Link 4844421120 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 4844421120 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 4844421120 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 4844421120 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 4844421120 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 4844421120 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 4844421120 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 4844421120 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 4844421120 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2310 (select marks 7) ⟨5326494985651883789798,5326497797314365934602,24520306434752,24520319176211,Data.p0262,true⟩) 5328800775020917721329 5328803587925435704013 24520782308355 24520795053910 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2310 ⟨5326494985651883789798,5326497797314365934602,24520306434752,24520319176211,Data.p0262,true⟩) 5328800775020917721329 5328803587925435704013 24520782308355 24520795053910 = true :=
  finish (i:=2310) mask leaf

end Psi094.Range34.Chunks.C0262
