import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0985
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6360662016
theorem step0 : Link 6360662016 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6360662016 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6360662016 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6360662016 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6360662016 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6360662016 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6360662016 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6360662016 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6360662016 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3033 (select marks 7) ⟨6993628767470729972760,6993632568771429023757,24819706827771,24819722530638,Data.p0985,true⟩) 6995939387330587499367 6995943190126896917924 24820069281720 24820084988683 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3033 ⟨6993628767470729972760,6993632568771429023757,24819706827771,24819722530638,Data.p0985,true⟩) 6995939387330587499367 6995943190126896917924 24820069281720 24820084988683 = true :=
  finish (i:=3033) mask leaf

end Psi094.Range34.Chunks.C0985
