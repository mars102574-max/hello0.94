import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2608
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9764339712
theorem step0 : Link 9764339712 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9764339712 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9764339712 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9764339712 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9764339712 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9764339712 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9764339712 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9764339712 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9764339712 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9764339712 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9764339712 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4656 (select marks 9) ⟨10736040521193446724703,10736047218727722729000,25290958346150,25290980696825,Data.p2608,true⟩) 10738344993484782839832 10738351693076805129089 25291194467664 25291216822435 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4656 ⟨10736040521193446724703,10736047218727722729000,25290958346150,25290980696825,Data.p2608,true⟩) 10738344993484782839832 10738351693076805129089 25291194467664 25291216822435 = true :=
  finish (i:=4656) mask leaf

end Psi094.Range34.Chunks.C2608
