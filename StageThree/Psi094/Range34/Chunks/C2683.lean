import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2683
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9921626112
theorem step0 : Link 9921626112 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9921626112 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9921626112 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9921626112 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9921626112 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9921626112 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9921626112 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9921626112 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9921626112 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9921626112 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9921626112 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4731 (select marks 9) ⟨10908983788134137655302,10908990642442517621968,25308528226667,25308550884542,Data.p2683,true⟩) 10911285217065091262899 10911292073474754320702 25308760605328 25308783267299 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4731 ⟨10908983788134137655302,10908990642442517621968,25308528226667,25308550884542,Data.p2683,true⟩) 10911285217065091262899 10911292073474754320702 25308760605328 25308783267299 = true :=
  finish (i:=4731) mask leaf

end Psi094.Range34.Chunks.C2683
