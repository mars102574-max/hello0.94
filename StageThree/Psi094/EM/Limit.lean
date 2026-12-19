import Psi094.EM.UpperLimit
import Psi094.EM.E4096.ClosedWindow

namespace Psi094.EM
open Generated.Psi094.EM
open Buthe.StageTwo

theorem right_gains : ∀ p ∈ UpperLimit.gains, HasRoot p := by
  rw [show UpperLimit.gains = E4096.ClosedWindow.raw by decide +kernel]
  exact E4096.ClosedWindow.gains

theorem count_to_4096 : ZetaWindow.count 0 4096 ≤ 3573 := UpperLimit.upper right_gains
theorem upper4096 : ZetaWindow.count ((2000:ℕ):ℝ) ((4096:ℕ):ℝ) ≤ 2056 :=
  UpperLimit.additional right_gains
#print axioms count_to_4096
#print axioms upper4096
end Psi094.EM
