import Psi094.Range34.Narrow.N0

namespace Psi094.Range34.Chunks.C0790
open Psi094.Range32 (bits width runWide finalOK)
set_option maxHeartbeats 0
set_option maxRecDepth 262144
open Narrow.N0
def marks : List Nat := mkN34_0 5951717376
theorem step0 : Link 5951717376 g0 0 (select marks 0) := by
  unfold Link
  decide +kernel
theorem step1 : Link 5951717376 g1 (select marks 0) (select marks 1) := by
  unfold Link
  decide +kernel
theorem step2 : Link 5951717376 g2 (select marks 1) (select marks 2) := by
  unfold Link
  decide +kernel
theorem step3 : Link 5951717376 g3 (select marks 2) (select marks 3) := by
  unfold Link
  decide +kernel
theorem step4 : Link 5951717376 g4 (select marks 3) (select marks 4) := by
  unfold Link
  decide +kernel
theorem step5 : Link 5951717376 g5 (select marks 4) (select marks 5) := by
  unfold Link
  decide +kernel
theorem step6 : Link 5951717376 g6 (select marks 5) (select marks 6) := by
  unfold Link
  decide +kernel
theorem step7 : Link 5951717376 g7 (select marks 6) (select marks 7) := by
  unfold Link
  decide +kernel

theorem mask : Link 5951717376 bank0 0 (select marks 7) := by
  rw [Narrow.N0.same]
  exact (((((((step0.chain step1).chain step2).chain step3).chain step4).chain step5).chain step6).chain step7)

theorem leaf : finalOK (walk 2838 (select marks 7) ⟨6543967510624143375865,6543971027207999268044,24746641853485,24746656757632,Data.p0790,true⟩) 6546271725604382818248 6546275243611662826080 24747029207567 24747044115810 = true := by decide +kernel

theorem ok : finalOK (runWide bank0 2838 ⟨6543967510624143375865,6543971027207999268044,24746641853485,24746656757632,Data.p0790,true⟩) 6546271725604382818248 6546275243611662826080 24747029207567 24747044115810 = true :=
  finish (i:=2838) mask leaf

end Psi094.Range34.Chunks.C0790
