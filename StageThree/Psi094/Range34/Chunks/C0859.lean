import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0859
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6096420864
theorem step0 : Link 6096420864 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6096420864 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6096420864 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6096420864 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6096420864 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6096420864 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6096420864 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6096420864 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6096420864 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2907 (select marks 7) ⟨6703084426276052408845,6703088042079741185037,24773054196711,24773069383482,Data.p0859,true⟩) 6705390146389541830586 6705393763641272052238 24773432358149 24773447549016 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2907 ⟨6703084426276052408845,6703088042079741185037,24773054196711,24773069383482,Data.p0859,true⟩) 6705390146389541830586 6705393763641272052238 24773432358149 24773447549016 = true :=
  finish (i:=2907) mask leaf

end Psi094.Range34.Chunks.C0859
