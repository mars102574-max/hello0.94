import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C1760
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 7985954816
theorem step0 : Link 7985954816 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 7985954816 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 7985954816 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 7985954816 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 7985954816 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 7985954816 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 7985954816 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 7985954816 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 7985954816 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 7985954816 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 7985954816 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 3808 (select marks 9) ⟨8780624102897643311188,8780629169959624293937,25069900826987,25069919704254,Data.p1760,true⟩) 8782935957909644040471 8782941026969310925855 25070189523856 25070208405219 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 3808 ⟨8780624102897643311188,8780629169959624293937,25069900826987,25069919704254,Data.p1760,true⟩) 8782935957909644040471 8782941026969310925855 25070189523856 25070208405219 = true :=
  finish (i:=3808) mask leaf

end Psi094.Range34.Chunks.C1760
