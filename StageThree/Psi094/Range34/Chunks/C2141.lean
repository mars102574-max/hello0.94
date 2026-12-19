import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2141
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8784969728
theorem step0 : Link 8784969728 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8784969728 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8784969728 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8784969728 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8784969728 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8784969728 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8784969728 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8784969728 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8784969728 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8784969728 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8784969728 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4189 (select marks 9) ⟨9659170069069661521669,9659175837367377249115,25174747011849,25174767449692,Data.p2141,true⟩) 9661479675319697246919 9661485445525549858022 25175009453916 25175029895855 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4189 ⟨9659170069069661521669,9659175837367377249115,25174747011849,25174767449692,Data.p2141,true⟩) 9661479675319697246919 9661485445525549858022 25175009453916 25175029895855 = true :=
  finish (i:=4189) mask leaf

end Psi094.Range34.Chunks.C2141
