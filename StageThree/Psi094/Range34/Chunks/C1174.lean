import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C1174
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 6757023744
theorem step0 : Link 6757023744 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 6757023744 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 6757023744 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 6757023744 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 6757023744 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 6757023744 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 6757023744 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 6757023744 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 6757023744 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 3222 (select marks 7) ⟨7429442217298758401771,7429446307869310556537,24886171893966,24886188370977,Data.p1174,true⟩) 7431750811316911860757 7431754903448204630559 24886513089795 24886529570902 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 3222 ⟨7429442217298758401771,7429446307869310556537,24886171893966,24886188370977,Data.p1174,true⟩) 7431750811316911860757 7431754903448204630559 24886513089795 24886529570902 = true :=
  finish (i:=3222) mask leaf

end Psi094.Range34.Chunks.C1174
