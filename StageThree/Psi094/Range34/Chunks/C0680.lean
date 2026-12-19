import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0680
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5721030656
theorem step0 : Link 5721030656 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5721030656 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5721030656 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5721030656 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5721030656 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5721030656 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5721030656 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5721030656 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5721030656 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2728 (select marks 7) ⟨6290360607130237953142,6290363968896195403203,24703177510604,24703191964191,Data.p0680,true⟩) 6292664481240771310360 6292667844391731389626 24703580481044 24703594938727 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2728 ⟨6290360607130237953142,6290363968896195403203,24703177510604,24703191964191,Data.p0680,true⟩) 6292664481240771310360 6292667844391731389626 24703580481044 24703594938727 = true :=
  finish (i:=2728) mask leaf

end Psi094.Range34.Chunks.C0680
