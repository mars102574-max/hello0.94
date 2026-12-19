import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1048
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6492782592
theorem step0 : Link 6492782592 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6492782592 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6492782592 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6492782592 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6492782592 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6492782592 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6492782592 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6492782592 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6492782592 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3096 (select marks 7) ⟨7138861715878865392972,7138865611999432898136,24842311229599,24842327190514,Data.p1048,true⟩) 7141169384344869022101 7141173281980479421966 24842666309169 24842682274180 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3096 ⟨7138861715878865392972,7138865611999432898136,24842311229599,24842327190514,Data.p1048,true⟩) 7141169384344869022101 7141173281980479421966 24842666309169 24842682274180 = true :=
  finish (i:=3096) mask leaf

end Psi094.Range34.Chunks.C1048
