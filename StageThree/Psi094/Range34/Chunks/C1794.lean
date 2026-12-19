import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1794
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8057257984
theorem step0 : Link 8057257984 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8057257984 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8057257984 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8057257984 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8057257984 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8057257984 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8057257984 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8057257984 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8057257984 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8057257984 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8057257984 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3842 (select marks 9) ⟨8859029938250872912913,8859035066078627412083,25079674242247,25079693258778,Data.p1794,true⟩) 8861339300356633455702 8861344429966486316085 25079960384588 25079979405215 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3842 ⟨8859029938250872912913,8859035066078627412083,25079674242247,25079693258778,Data.p1794,true⟩) 8861339300356633455702 8861344429966486316085 25079960384588 25079979405215 = true :=
  finish (i:=3842) mask leaf

end Psi094.Range34.Chunks.C1794
