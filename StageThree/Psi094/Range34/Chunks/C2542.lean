import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2542
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9625927680
theorem step0 : Link 9625927680 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9625927680 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9625927680 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9625927680 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9625927680 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9625927680 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9625927680 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9625927680 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9625927680 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9625927680 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9625927680 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4590 (select marks 9) ⟨10583824355253766392189,10583830916607458270463,25275261130781,25275283211120,Data.p2542,true⟩) 10586137254785107051605 10586143818180917938045 25275500647173 25275522731608 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4590 ⟨10583824355253766392189,10583830916607458270463,25275261130781,25275283211120,Data.p2542,true⟩) 10586137254785107051605 10586143818180917938045 25275500647173 25275522731608 = true :=
  finish (i:=4590) mask leaf

end Psi094.Range34.Chunks.C2542
