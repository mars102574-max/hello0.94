import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0346
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5020581888
theorem step0 : Link 5020581888 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5020581888 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5020581888 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5020581888 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5020581888 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5020581888 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5020581888 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5020581888 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5020581888 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2394 (select marks 7) ⟨5520185593649749654987,5520188511047990314083,24559578675022,24559591760545,Data.p0346,true⟩) 5522496561114713518708 5522499479786635644687 24560037854701 24560050944320 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2394 ⟨5520185593649749654987,5520188511047990314083,24559578675022,24559591760545,Data.p0346,true⟩) 5522496561114713518708 5522499479786635644687 24560037854701 24560050944320 = true :=
  finish (i:=2394) mask leaf

end Psi094.Range34.Chunks.C0346
