import Psi094.EM.Upper16384
import Psi094.EM.G16384.ClosedWindow

namespace Psi094.EM.At16384
open Generated.Psi094.EM
open Buthe.StageTwo

theorem right_gains : ∀ p ∈ Upper16384.gains, HasRoot p := by
  rw [show Upper16384.gains = G16384.ClosedWindow.raw by decide +kernel]
  exact G16384.ClosedWindow.gains

theorem count_to_16384 : ZetaWindow.count 0 16384 ≤ 17905 := Upper16384.upper right_gains
#print axioms count_to_16384
end Psi094.EM.At16384
