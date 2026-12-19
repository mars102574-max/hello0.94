import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2288
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9093251072
theorem step0 : Link 9093251072 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9093251072 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9093251072 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9093251072 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9093251072 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9093251072 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9093251072 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9093251072 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9093251072 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9093251072 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9093251072 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4336 (select marks 9) ⟨9998137689446810523926,9998143741708137357335,25212669040208,25212690080163,Data.p2288,true⟩) 10000446815959672823080 10000452870182612092078 25212922585846 25212943629897 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4336 ⟨9998137689446810523926,9998143741708137357335,25212669040208,25212690080163,Data.p2288,true⟩) 10000446815959672823080 10000452870182612092078 25212922585846 25212943629897 = true :=
  finish (i:=4336) mask leaf

end Psi094.Range34.Chunks.C2288
