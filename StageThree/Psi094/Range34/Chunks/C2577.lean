import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2577
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9699328000
theorem step0 : Link 9699328000 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9699328000 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9699328000 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9699328000 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9699328000 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9699328000 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9699328000 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9699328000 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9699328000 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9699328000 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9699328000 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4625 (select marks 9) ⟨10664557229622919683475,10664563863016806297293,25283613313801,25283635537500,Data.p2577,true⟩) 10666867770827954260368 10666874406291707321535 25283851017814 25283873245609 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4625 ⟨10664557229622919683475,10664563863016806297293,25283613313801,25283635537500,Data.p2577,true⟩) 10666867770827954260368 10666874406291707321535 25283851017814 25283873245609 = true :=
  finish (i:=4625) mask leaf

end Psi094.Range34.Chunks.C2577
