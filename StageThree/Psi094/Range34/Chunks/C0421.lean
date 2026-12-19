import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0421
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5177868288
theorem step0 : Link 5177868288 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5177868288 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5177868288 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5177868288 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5177868288 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5177868288 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5177868288 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5177868288 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5177868288 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2469 (select marks 7) ⟨5693117396976828700698,5693120410758497066428,24593495788267,24593509180990,Data.p0421,true⟩) 5695422787558120145446 5695425802636196166946 24593941022338 24593954419157 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2469 ⟨5693117396976828700698,5693120410758497066428,24593495788267,24593509180990,Data.p0421,true⟩) 5695422787558120145446 5695425802636196166946 24593941022338 24593954419157 = true :=
  finish (i:=2469) mask leaf

end Psi094.Range34.Chunks.C0421
