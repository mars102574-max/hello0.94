import Psi094.EM.Upper8192
import Psi094.EM.F8192.ClosedWindow

namespace Psi094.EM.At8192
open Generated.Psi094.EM
open Buthe.StageTwo

theorem right_gains : ∀ p ∈ Upper8192.gains, HasRoot p := by
  rw [show Upper8192.gains = F8192.ClosedWindow.raw by decide +kernel]
  exact F8192.ClosedWindow.gains

theorem count_to_8192 : ZetaWindow.count 0 8192 ≤ 8049 := Upper8192.upper right_gains
#print axioms count_to_8192
end Psi094.EM.At8192
