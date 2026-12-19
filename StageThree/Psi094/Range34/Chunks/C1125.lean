import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1125
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6654263296
theorem step0 : Link 6654263296 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6654263296 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6654263296 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6654263296 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6654263296 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6654263296 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6654263296 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6654263296 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6654263296 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3173 (select marks 7) ⟨7316462948806121477403,7316466963278718223665,24869322251646,24869338527953,Data.p1125,true⟩) 7318771186151014890911 7318775202165874174062 24869668715704 24869684996107 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3173 ⟨7316462948806121477403,7316466963278718223665,24869322251646,24869338527953,Data.p1125,true⟩) 7318771186151014890911 7318775202165874174062 24869668715704 24869684996107 = true :=
  finish (i:=3173) mask leaf

end Psi094.Range34.Chunks.C1125
