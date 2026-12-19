import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2142
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8787066880
theorem step0 : Link 8787066880 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8787066880 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8787066880 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8787066880 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8787066880 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8787066880 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8787066880 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8787066880 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8787066880 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8787066880 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8787066880 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4190 (select marks 9) ⟨9661479675319697246919,9661485445525549858022,25175009453916,25175029895855,Data.p2142,true⟩) 9663782520961568195453 9663788293060932131846 25175271833352 25175292279387 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4190 ⟨9661479675319697246919,9661485445525549858022,25175009453916,25175029895855,Data.p2142,true⟩) 9663782520961568195453 9663788293060932131846 25175271833352 25175292279387 = true :=
  finish (i:=4190) mask leaf

end Psi094.Range34.Chunks.C2142
