import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1107
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6616514560
theorem step0 : Link 6616514560 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6616514560 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6616514560 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6616514560 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6616514560 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6616514560 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6616514560 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6616514560 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6616514560 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3155 (select marks 7) ⟨7274950689659538730644,7274954676300562235804,24863067156830,24863083359409,Data.p1107,true⟩) 7277257463877131387871 7277261452055935899511 24863415597247 24863431803922 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3155 ⟨7274950689659538730644,7274954676300562235804,24863067156830,24863083359409,Data.p1107,true⟩) 7277257463877131387871 7277261452055935899511 24863415597247 24863431803922 = true :=
  finish (i:=3155) mask leaf

end Psi094.Range34.Chunks.C1107
