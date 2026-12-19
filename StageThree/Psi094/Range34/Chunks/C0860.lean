import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0860
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6098518016
theorem step0 : Link 6098518016 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6098518016 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6098518016 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6098518016 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6098518016 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6098518016 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6098518016 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6098518016 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6098518016 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2908 (select marks 7) ⟨6705390146389541830586,6705393763641272052238,24773432358149,24773447549016,Data.p0860,true⟩) 6707699778711115421171 6707703397414055038892 24773810389566 24773825584529 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2908 ⟨6705390146389541830586,6705393763641272052238,24773432358149,24773447549016,Data.p0860,true⟩) 6707699778711115421171 6707703397414055038892 24773810389566 24773825584529 = true :=
  finish (i:=2908) mask leaf

end Psi094.Range34.Chunks.C0860
