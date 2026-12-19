import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2580
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9705619456
theorem step0 : Link 9705619456 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9705619456 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9705619456 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9705619456 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9705619456 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9705619456 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9705619456 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9705619456 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9705619456 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9705619456 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9705619456 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4628 (select marks 9) ⟨10671484936187489527571,10671491575771017124779,25284326271723,25284348507710,Data.p2580,true⟩) 10673793064676943734698 10673799706329304936787 25284563821662 25284586061745 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4628 ⟨10671484936187489527571,10671491575771017124779,25284326271723,25284348507710,Data.p2580,true⟩) 10673793064676943734698 10673799706329304936787 25284563821662 25284586061745 = true :=
  finish (i:=4628) mask leaf

end Psi094.Range34.Chunks.C2580
