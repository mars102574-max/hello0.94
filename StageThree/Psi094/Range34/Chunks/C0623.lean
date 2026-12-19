import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0623
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5601492992
theorem step0 : Link 5601492992 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5601492992 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5601492992 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5601492992 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5601492992 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5601492992 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5601492992 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5601492992 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5601492992 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2671 (select marks 7) ⟨6158898403277894542161,6158901686337422698791,24679960578294,24679974798409,Data.p0623,true⟩) 6161198878588206214413 6161202163010972656756 24680372146702 24680386370913 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2671 ⟨6158898403277894542161,6158901686337422698791,24679960578294,24679974798409,Data.p0623,true⟩) 6161198878588206214413 6161202163010972656756 24680372146702 24680386370913 = true :=
  finish (i:=2671) mask leaf

end Psi094.Range34.Chunks.C0623
