import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0564
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5477761024
theorem step0 : Link 5477761024 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5477761024 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5477761024 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5477761024 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5477761024 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5477761024 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5477761024 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5477761024 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5477761024 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2612 (select marks 7) ⟨6022854514716322825205,6022857717762384499985,24655401238448,24655415216899,Data.p0564,true⟩) 6025156880353345340353 6025160084743439464185 24655822101665 24655836084212 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2612 ⟨6022854514716322825205,6022857717762384499985,24655401238448,24655415216899,Data.p0564,true⟩) 6025156880353345340353 6025160084743439464185 24655822101665 24655836084212 = true :=
  finish (i:=2612) mask leaf

end Psi094.Range34.Chunks.C0564
