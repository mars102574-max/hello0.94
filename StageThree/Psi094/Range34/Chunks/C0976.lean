import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0976
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6341787648
theorem step0 : Link 6341787648 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6341787648 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6341787648 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6341787648 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6341787648 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6341787648 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6341787648 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6341787648 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6341787648 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3024 (select marks 7) ⟨6972890524796250056151,6972894312690488014903,24816439354179,24816455020182,Data.p0976,true⟩) 6975194748078939693629 6975198537460919555674 24816802886689 24816818556788 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3024 ⟨6972890524796250056151,6972894312690488014903,24816439354179,24816455020182,Data.p0976,true⟩) 6975194748078939693629 6975198537460919555674 24816802886689 24816818556788 = true :=
  finish (i:=3024) mask leaf

end Psi094.Range34.Chunks.C0976
