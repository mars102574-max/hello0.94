import Psi094.Range34.Narrow.N1

namespace Psi094.Range34.Chunks.C2259
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N1
def marks : List Nat := mkN34_1 9032433664
theorem step0 : Link 9032433664 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 9032433664 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 9032433664 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 9032433664 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 9032433664 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 9032433664 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 9032433664 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 9032433664 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel
theorem step8 : Link 9032433664 g8 (select marks 7) (select marks 8) := by
  unfold Link
  decide +kernel
theorem step9 : Link 9032433664 g9 (select marks 8) (select marks 9) := by
  unfold Link
  decide +kernel

theorem mask : Link 9032433664 bank1 0 (select marks 9) := by
  rw [Narrow.N1.same]
  exact (((((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7).chain step8).chain step9)

theorem leaf : finalOK (walk 4307 (select marks 9) ⟨9931266065086754477795,9931272060676914363027,25205290667040,25205311588211,Data.p2259,true⟩) 9933568101137870228561 9933574098661734964980 25205545919677 25205566844944 = true := by decide +kernel

theorem ok : finalOK (runWide bank1 4307 ⟨9931266065086754477795,9931272060676914363027,25205290667040,25205311588211,Data.p2259,true⟩) 9933568101137870228561 9933574098661734964980 25205545919677 25205566844944 = true :=
  finish (i:=4307) mask leaf

end Psi094.Range34.Chunks.C2259
