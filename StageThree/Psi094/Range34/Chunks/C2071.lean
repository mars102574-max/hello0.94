import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2071
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 8638169088
theorem step0 : Link 8638169088 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 8638169088 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 8638169088 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 8638169088 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 8638169088 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 8638169088 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 8638169088 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 8638169088 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 8638169088 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 8638169088 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 8638169088 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4119 (select marks 9) ⟨9497785248423742638657,9497790884322117633488,25156218629582,25156238780705,Data.p2071,true⟩) 9500091695962603154187 9500097333741015896029 25156485531201 25156505686420 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4119 ⟨9497785248423742638657,9497790884322117633488,25156218629582,25156238780705,Data.p2071,true⟩) 9500091695962603154187 9500097333741015896029 25156485531201 25156505686420 = true :=
  finish (i:=4119) mask leaf

end Psi094.Range34.Chunks.C2071
