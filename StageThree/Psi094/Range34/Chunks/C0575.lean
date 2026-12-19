import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0575
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5500829696
theorem step0 : Link 5500829696 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5500829696 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5500829696 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5500829696 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5500829696 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5500829696 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5500829696 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5500829696 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5500829696 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2623 (select marks 7) ⟨6048205529236135392216,6048208747099762450119,24660021897187,24660035920694,Data.p0575,true⟩) 6050514084477925467589 6050517303692938269839 24660440995769 24660455023372 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2623 ⟨6048205529236135392216,6048208747099762450119,24660021897187,24660035920694,Data.p0575,true⟩) 6050514084477925467589 6050517303692938269839 24660440995769 24660455023372 = true :=
  finish (i:=2623) mask leaf

end Psi094.Range34.Chunks.C0575
