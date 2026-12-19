import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2017
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8524922880
theorem step0 : Link 8524922880 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8524922880 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8524922880 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8524922880 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8524922880 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8524922880 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8524922880 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8524922880 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8524922880 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8524922880 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8524922880 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4065 (select marks 9) ⟨9373265684496484073295,9373271219336931310539,25141708871232,25141728801171,Data.p2017,true⟩) 9375568187123816132225 9375573723821505367240 25141979318006 25141999252041 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4065 ⟨9373265684496484073295,9373271219336931310539,25141708871232,25141728801171,Data.p2017,true⟩) 9375568187123816132225 9375573723821505367240 25141979318006 25141999252041 = true :=
  finish (i:=4065) mask leaf

end Psi094.Range34.Chunks.C2017
