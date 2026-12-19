import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1900
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8279556096
theorem step0 : Link 8279556096 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8279556096 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8279556096 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8279556096 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8279556096 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8279556096 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8279556096 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8279556096 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8279556096 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8279556096 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8279556096 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3948 (select marks 9) ⟨9103492920728353834620,9103498239714397719091,25109598346028,25109617796735,Data.p1900,true⟩) 9105796952550637425399 9105802273352841365838 25109876806623 25109896261426 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3948 ⟨9103492920728353834620,9103498239714397719091,25109598346028,25109617796735,Data.p1900,true⟩) 9105796952550637425399 9105802273352841365838 25109876806623 25109896261426 = true :=
  finish (i:=3948) mask leaf

end Psi094.Range34.Chunks.C1900
