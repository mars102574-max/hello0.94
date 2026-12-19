import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2563
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9669967872
theorem step0 : Link 9669967872 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9669967872 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9669967872 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9669967872 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9669967872 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9669967872 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9669967872 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9669967872 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9669967872 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9669967872 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9669967872 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4611 (select marks 9) ⟨10632264324172482737703,10632270928658214285067,25280280050338,25280302216693,Data.p2563,true⟩) 10634568000551870944044 10634574607078915834381 25280518476001 25280540646452 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4611 ⟨10632264324172482737703,10632270928658214285067,25280280050338,25280302216693,Data.p2563,true⟩) 10634568000551870944044 10634574607078915834381 25280518476001 25280540646452 = true :=
  finish (i:=4611) mask leaf

end Psi094.Range34.Chunks.C2563
